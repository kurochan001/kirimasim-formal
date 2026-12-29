# kirimasim-formal 開発引き継ぎ

2026年12月30日。独自 CLI の初版は `97fcdeb` です。[PR #12](https://github.com/kurochan001/kirimasim-formal/pull/12) で [InFormal `51f310a164b7`](https://github.com/mayurkubavat/informal/tree/51f310a164b7a4a5787a46a68b608d1b20ee0ee3) を取り込みました。svlang は `6c25f244` です。以後の取り込み位置は [開発・上流同期の手順](kirima/DEVELOPMENT.ja.md) で確認します。

**2026年12月14日のハンドオフ**　シリーズ全体の調査からこのフォークに残った作業を、[2026年12月14日のノート](kirima/handoff-2026-12-14.ja.md)にまとめました。多ビットの確認と非有界のエンジンの入口の提案、上流の等価性のコマンドの調査です。コミットの trailer は `Assisted-by: <ツール>:<モデル>` で、`Co-Authored-By` は付けません（同じ日に保守者が、シリーズのすべてのリポジトリでそろえると決定）。

**最初に確認すること**　このフォークの担当は、有界モデル検査（BMC）を外部から安定して実行し、判定と根拠を残すことです。まず [日本語の使い方](kirima/README.ja.md) を開き、下記の試験を再現してください。次の開発候補は、仮定が矛盾する最初の時点を正確に記録することです。

## Claude Code での開始方法

このリポジトリのルートで Claude Code を起動し、「`HANDOFF.md` を読み、現状と次の変更候補を確認してください」と伝えます。毎回読み込む場合は手元の `CLAUDE.local.md` に次の1行を追加できます。既存の設定は残してください。

```text
@HANDOFF.md
```

[リポジトリの検査](scripts/hygiene.sh) では `CLAUDE.md` と `CLAUDE.local.md` は追跡対象外です。共有する知識はこのファイルに集約します。

### Claude Code で変更する際のルール

1. 先に `git status -sb` と `git remote -v` を確認します。作業中の変更を残し、独自機能は `feature/*`、独自修正は `fix/*` に分けます。PR の既定の宛先は `kurochan001/kirimasim-formal:main` です。
2. 誤判定や回帰は小さな再現試験から始めます。上流固有の問題は最新の素の InFormal でも切り分けます。上流へ提出する変更は `upstream/main` から分岐し、独自 CLI を混ぜません。上流への投稿と CLA 同意は通常のフォーク作業に含めません。
3. 下記の試験と `git diff --check` を実行します。検証したコミット、コマンド、結果、未実施の項目を PR に残します。更新の自動マージや共有ブランチの履歴の書き換えはしません。

## コードの入口

| 場所 | 確認する内容 |
|---|---|
| [追加 CLI](crates/informal-cli/src/bin/kirimasim-formal.rs) | `run` が引数検査、Tcl 生成、子プロセス実行を担当。`classify` が上流 JSON と Tcl の台帳を照合し、終了値を決定します。末尾に Rust 単体試験があります。 |
| [Cargo.toml](crates/informal-cli/Cargo.toml) | 追加バイナリと上流の `informal` が共存します。既定の実行対象は `informal` です。 |
| [CLI 試験](kirima/smoke.py) ・ [最小例](kirima/reg1.sv) | 反例、矛盾、空の検査、未達、出力先や引数の異常を実際のプロセスで確認します。 |
| [上流のシェル仕様](docs/fpv-shell.md) ・ [依存の固定](Cargo.lock) | 上流を更新したら Tcl の出力と `informal.shell/1` の項目を確認します。 |

## 動作確認

リポジトリのルートから Bash で実行します。初回は [ビルド手順](kirima/README.ja.md) に従い、Rust 1.100.0、Tcl 8.6 の開発環境、Python 3 と単体 CaDiCaL を準備します。`INFORMAL_CADICAL_DIR` はビルド済みのソースルートです。

```bash
set -eu
test -f "$INFORMAL_CADICAL_DIR/build/libcadical.a"
python3 -m unittest discover -s kirima -p 'test_*.py' -v
bash kirima/check.sh
tmp=$(mktemp -d target/handoff.XXXXXX)
target/release/kirimasim-formal reg1 4 kirima/reg1.sv "$tmp/run"
cat "$tmp/run/report.json"
```

[取り込み時のLinux試験](https://github.com/kurochan001/kirimasim-formal/actions/runs/52635433369)は39件です。generate 対応を含む版では Rust 5件、CLI 8件、[サンプル境界・台帳](kirima/boundaries.py) 10件、同期処理8件、反例再検証1件、仮定検査12件の計44件になります。最小例は終了値0、`BOUNDED_SAFE`、`cp_one` が `COVERED` です。2つの実行ファイルは同じディレクトリに置きます。単体 CaDiCaL rel-3.0.1 を使い、Bitwuzla は無効です。

反例再検証は `informal-cert` に移動しました。フィルターが0件でも Cargo は成功するため、[試験スクリプト](kirima/check.sh) で対象の成功を確認します。4枠での段階起動時にメモリ使用量が急増したため、仮定検査12件に限り `INFORMAL_PORTFOLIO_STAGED=0` を指定します。通常の CLI の設定は維持しています。

## 判断を誤りやすい箇所

- [#10](https://github.com/kurochan001/kirimasim-formal/issues/10) は上流の更新後も再現します。追加 CLI はマクロ展開後の generate 制御式で `inside`、`==?`、`!=?` を検出すると終了値2で停止します。上流シェルにはこの対策がありません。解除する前に、最小例で時点1の反例が出ることと、評価不能な条件が黙って落ちないことを確認します。
- [#8](https://github.com/kurochan001/kirimasim-formal/issues/8) の階層名は、Tcl の一覧、JSON、VCD のファイル名で表記が異なります。ID は `counts[2].cp` のように保持し、波形は `vcd` 欄のパスから読みます。別の目標と同じファイルを参照した場合は終了値3です。
- `TOP DEPTH SOURCE.sv NEW_DIR` の順に渡します。深さは2〜256サンプル。深さ3は時点0・1・2で、Tcl の `-bound` は2です。初回だけのリセット条件は SV に書き、`reset -none` を維持します。
- 追加 CLI は `informal-bmc` を選択します。上流には帰納法や IC3 もあります。現行の有界判定を `PROVEN` に昇格させる根拠には使えません。
- 上流のシェルは反例があっても終了値0になり得ます。`stdout.log` の `KF_ALL` と種別ごとの一覧、`raw.json`、`work/*.vcd`、最後に `report.json` を照合します。assume は Tcl から取得します。現在の CLI は VCD の存在とサイズを確認します。信号値の再計算は呼び出し側の役割です。
- 終了値は 0 が全目標適合、1 が反例、2 が入力不備・対象0件・経路消失、3 が実行や証拠の異常、4 が未決着です。空の台帳、未知の形式、検査期間の不足、未確認の必須 cover で成功を返さないようにします。

## 次の変更候補と完了条件

1. **仮定の境界を区別する。** 初期値0から増えるカウンターで、常に偽の仮定と、初回だけ真の仮定を別々に試します。`check_assumptions` の値は両方とも0になり得ます。初回の充足性を独立に確認するまでは `assumption_depth_raw` を残し、最初の矛盾時点を推測しません。
2. **追加済みの境界試験を維持する。** 時点0だけ合法な場合には、時点0で発生した反例を残し、全体を `INCONSISTENT` とします。初期矛盾では反例を生成しません。時点1での違反と時点3での経路消失が共存する例でも両方の情報を保持します。
3. **多ビット化に備える。** まず小さな同期 FIFO の占有数で、深さの境界、満杯時の書込み、ラベル、ベクターのビット順を検査します。階層 ID の扱いを拡張する際は同名ラベルを混同しない試験を加えます。

v0.2.1 で検出した Rust ファイルの行数超過は今回の取り込みで解消し、`scripts/hygiene.sh` が通りました。上流差分の `git diff --check` では VCD の末尾空白を検査する2ファイルと `ui/src/styles.css` 末尾の空行が報告されます。

公開フォークです。再現例は公開可能な最小設計を使い、実案件の入力、生成波形、環境固有のパスをコミットから除外します。上流更新では [LICENSE](LICENSE) と [NOTICE](NOTICE) を保持します。上流への貢献手順は [CONTRIBUTING.md](CONTRIBUTING.md) にあります。
