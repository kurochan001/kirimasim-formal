# kirimasim-formal

[InFormal](https://github.com/mayurkubavat/informal) をベースに、同期 RTL の有界モデル検査（BMC）をバッチ実行するための CLI を追加したフォークです。上流の `informal` コマンド、証明エンジン、ライセンス、NOTICE は維持しています。

[オープンソースツールと認められた用途](../docs/OPEN_SOURCE_TOOLS.ja.md)

[開発・上流同期の手順](DEVELOPMENT.ja.md) ・ [開発引き継ぎ](../HANDOFF.md)

## ビルドと試験

Linux x86-64 で Rust 1.100.0、C++ コンパイラー、make、Tcl 8.6 の開発ヘッダー、Python 3 を使います。下記はフォークのルートで実行します。上流の [Cargo.lock](../Cargo.lock) で固定した svlang と単体の CaDiCaL を使います。Word-level エンジンを使用しない最小構成です。ローカルに別のエンジンがある場合はビルドログで依存関係を確認してください。

~~~bash
git clone --depth 1 --branch rel-3.0.1 https://github.com/arminbiere/cadical.git ../cadical
export INFORMAL_CADICAL_DIR="$(cd ../cadical && pwd)"
test "$(git -C "$INFORMAL_CADICAL_DIR" rev-parse HEAD)" = c60730422e758ef1cebe7aeddf2dda31c996bf04
(cd "$INFORMAL_CADICAL_DIR" && ./configure -fPIC && make -j4)
python3 -m unittest discover -s kirima -p 'test_*.py' -v
bash kirima/check.sh
target/release/kirimasim-formal reg1 4 kirima/reg1.sv target/run-reg1
~~~

同じディレクトリにある `informal` を子プロセスとして使います。上記の例はクロックの直前に入力した値が次のサンプルに出力されることを確認します。サンプル0〜3の範囲で違反がなく、指定した cover に到達すると終了値は0です。

## 入出力

~~~text
kirimasim-formal TOP DEPTH SOURCE.sv NEW_DIR
~~~

- 自己完結した1ファイル、単一トップ、立ち上がりクロック clk、明示ラベル付き assert / assume / cover を対象にします。ラベルは英字または下線に始まる英数字と下線で指定します。自動名と衝突する接頭辞 `_assert_`、`_assume_`、`_cover_` は予約します。
- `report.json` の ID と仮定の一覧には、トップ名を除いた階層を残します。例えば `dut.counts[2].cp` は `counts[2].cp` になります。各階層名には整数の添字を付けられます。VCD のファイル名では角括弧が下線に置き換わるので、読み込みには各項目の `vcd` を使ってください。異なる目標が同じ波形ファイルを参照した場合は終了値3で停止します。
- 深さは2〜256サンプルです。最初のサンプルは0です。初期化条件は SV に明記し、シェルは `reset -none` で実行します。初期値を指定しない状態は任意です。
- [#10](https://github.com/kurochan001/kirimasim-formal/issues/10) の誤判定を避けるため、`if`・`case`・`for` generate の条件式、ラベル式、ループ制御式に `inside`、`==?`、`!=?` が含まれる場合は終了値2で停止します。例として `N inside {2, 3}` は `N == 2 || N == 3` と書けます。マクロ展開後に構文を検査し、診断を `stderr.log` に残します。上流の `informal` を直接呼ぶと、この検査は行われません。
- 出力先は新規ディレクトリに限定します。入力のコピー、実行 Tcl、標準出力と診断、上流の raw.json、共通形式の report.json、反例と到達例の VCD を格納します。設計情報を含むため公開範囲に注意してください。
- 既定でプロパティ単位3秒、prove 全体25秒とします。親プロセスで別途、起動と解析を含む制限時間を設定してください。対象は信頼できるローカル入力です。

| 終了値 | 意味 |
|---|---|
| 0 | BOUNDED_SAFE または COVERED。全必須 cover に到達 |
| 1 | FAILED。反例あり |
| 2 | 入力不備、検査0件、または必要な長さまで仮定を満たす経路がない INCONSISTENT |
| 3 | 実行エラー、未知のレポート、台帳不一致、証拠欠落 |
| 4 | INCONCLUSIVE。期限切れ、必須 cover 未確認など |

上流が扱える言語範囲やエンジン全てをこの追加コマンドで保証するものではありません。判定は有界です。対象の消失を検知するには、呼び出し側でも計画上の ID と両方の台帳を照合してください。複数の理由が重なる場合は経路の消失を優先し、既に得た反例を個別項目に残します。仮定検査が0のとき、初回も不可能か、初回だけ合法かの断定を避けます。

## 上流との差分

追加した Rust バイナリが上流と同じ版の svlang で generate 式を検査し、InFormal の Tcl シェルで BMC を実行して、台帳、深さ、VCD の存在と結果形式を検査します。上流の `cargo run -p informal-cli` の選択を保つため manifest に default-run を明示しました。上流のコードを取り込むときは Cargo.lock、JSON 形式、仮定検査、サンプル境界を再確認します。
