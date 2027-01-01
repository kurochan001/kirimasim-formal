# kirimasim-formal

このフォーク独自の変更に AI を利用しています。人が仕様と変更の採否を判断します。[AI 開発方針](AI_POLICY.ja.md)

**[English](README.md)**

[シリーズの全体構成](#シリーズの全体構成) · [開発計画と進捗](#開発計画と進捗) · [ビルドと実行](#ビルドと実行) · [結果の見方](#結果の見方) · [開発ガイド](kirima/DEVELOPMENT.ja.md)

[![Fork regression](https://github.com/kurochan001/kirimasim-formal/actions/workflows/fork-ci.yml/badge.svg?branch=main)](https://github.com/kurochan001/kirimasim-formal/actions/workflows/fork-ci.yml?query=branch%3Amain)
[![Weekly upstream check](https://github.com/kurochan001/kirimasim-formal/actions/workflows/upstream.yml/badge.svg?branch=main)](https://github.com/kurochan001/kirimasim-formal/actions/workflows/upstream.yml?query=branch%3Amain)
[![P1 complete](https://img.shields.io/badge/P1-complete-40556B)](#開発計画と進捗)
[![Rust 1.100.0](https://img.shields.io/badge/Rust-1.100.0-000000?logo=rust&logoColor=white)](rust-toolchain.toml)
[![Linux x86-64](https://img.shields.io/badge/Linux-x86__64-FCC624?logo=linux&logoColor=black)](#ビルドと実行)
[![Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)

**このフォークでの方針**

### 商用シミュレータおよびその他の商用EDAツールの取り扱い

商用製品のライセンス契約では、リバースエンジニアリング、競合製品の開発を目的とした利用、比較・評価結果の公開などが制限されている場合があります。

本プロジェクトでは、ライセンス契約への抵触を防ぎ、開発の独立性と検証の再現性を確保するため、個々の製品のライセンス条件にかかわらず、以下の行為を禁止します。

- 本プロジェクトの開発・調査・比較・検証を目的として、商用シミュレータやその他の商用EDAツールを実行すること
- これらの製品との動作・性能・実行結果の比較
- リバースエンジニアリングや内部動作の調査
- 上記の行為を第三者に依頼すること
- これらの製品の出力や診断情報を利用・投稿すること

第三者が取得した結果や、匿名化した抜粋・要約も禁止の対象です。ファイルの添付や外部リンクによる共有も禁止します。

実装や検証の根拠には、公開された規格・仕様、自作の最小再現例、解析解、独立した参照モデル、[プロジェクトが認めたオープンソースツール](docs/OPEN_SOURCE_TOOLS.ja.md)を使用してください。

## プロジェクトの概要

kirimasim-formal は、同期 RTL に対して SystemVerilog のアサーションを有界モデル検査（BMC）で検証するツールです。
[InFormal](https://github.com/mayurkubavat/informal) をフォークし、バッチ実行用のコマンドを追加しました。
設計と検査するサンプル数を指定すると、`assert` と `cover` ごとの判定を `report.json` に、反例と到達例の波形を VCD に保存します。

**P1 の初期結合が完了しました。** 次の目標は多ビットの同期 FIFO です。`BOUNDED_SAFE` が示すのは、指定した範囲で違反が見つからなかったことです。

[![固定版で P1 の初期結合が完了。次は P2 の多ビット RTL と同期 FIFO。P3〜P7 は計画中です。](docs/diagrams/development-progress.ja.svg)](#開発計画と進捗)

## シリーズの全体構成

[![kirimasim-unr が未達点を調べるために 2 方式の検査器を呼び出します。共通試験は両方式の結果を検算し、kirimasim で反例を再生できます。フォーマル検証の 3 リポジトリも kirima-meta の管理対象です。](docs/diagrams/related-repositories.ja.svg)](docs/diagrams/related-repositories.ja.svg)

緑の枠は [kirima-meta が版を管理する 17 リポジトリ](https://github.com/kurochan001/kirima-meta/blob/main/manifest.toml) の範囲です。
この図では、UVM と VS Code の 3 リポジトリを省いています。

| リポジトリ | 検証での役割 |
| --- | --- |
| **kirimasim-formal**（本リポジトリ） | svlang と CaDiCaL を使う InFormal を呼び出します。[Rust 製 CLI](crates/informal-cli/src/bin/kirimasim-formal.rs) が検査対象、深さ、VCD の有無とサイズを確認します。 |
| [kirimasim-formal-native](https://github.com/kurochan001/kirimasim-formal-native) | 同じ入力を slang と Z3 で独立に検査します。反例の信号値は JSON に記録します。 |
| [kirimasim-formal-tests](https://github.com/kurochan001/kirimasim-formal-tests) | 両方式を同じ条件で実行し、独立に求めた期待値と照合します。反例と到達例の信号値も検算します。 |
| [kirimasim](https://github.com/kurochan001/kirimasim) | 4 値シミュレーションで反例を再生し、UNR が使うカバレッジを出力します。 |
| [kirimasim-unr](https://github.com/kurochan001/kirimasim-unr) | カバレッジ未達点に到達できる入力列を探し、元の RTL で再生します。 |

## 開発計画と進捗

[フォーマル検証の共通仕様 0.2](https://github.com/kurochan001/kirimasim-formal-tests/blob/main/docs/spec.ja.md) に沿って、両方式で確認する範囲を段階的に広げます。
上流の InFormal には帰納法や IC3 もあります。現在の追加 CLI が使うのは BMC です。

| 段階 | 目標 | 進捗 |
| --- | --- | --- |
| P1 | IRQ 制御回路と 1 段バッファで、2 方式の有界検査と反例再生を確認 | [固定版](https://github.com/kurochan001/kirimasim-formal-tests/blob/main/versions.json) で**完了** |
| P2 | 多ビット、符号、ビット範囲、部分更新、パラメーター、階層ラベルに対応し、1 段・3 段の同期 FIFO で確認 | **次の目標** |
| P3 | 配列、リセット、SVA の検査範囲を広げ、任意の初期値を含む反例を再生 | 計画中 |
| P4 | k 帰納法の基底と帰納段階を分け、補助不変条件を検証 | 計画中 |
| P5 | IC3/PDR の不変条件を独立に確認し、非有界の証明に対応 | 計画中 |
| P6 | 性能とメモリー使用量を測定し、Linux・macOS での再現性と配布条件を確認 | 計画中 |
| P7 | 外部ツールと仮定や観測点をそろえて比較し、不一致を最小例に縮小 | 計画中 |

**UNR 連携の評価（F8、計画中）。** P2 と並行して、[U4b・U4c](https://github.com/kurochan001/kirimasim-unr/blob/main/docs/development-priorities.ja.md) の目標生成に着手する前に、固定したフォークの `informal shell` で [`check_cov`](docs/reference/tcl-commands.md#check_cov-common) を評価します。追加 CLI は従来どおり BMC を担当します。

1. 同じ RTL・初期条件・仮定で、取り込みなしと、対応を確認した既達点だけを `-import_coverage` で渡す場合を比べます。同じ行の別の分岐や別インスタンスの未達点まで解析を省いていないか調べます。
2. `-measure` と `-export_unr` の結果を、文・分岐・トグル・条件・式・FSM ごとに照合します。版、コマンド、解析を省いた点、仮定への依存、未決着の理由、所要時間、再生用入力列と独立検査用証明書の有無を記録します。証拠が取れない種類は比較にとどめます。

**P1 の共通試験**では、2026 年 12 月 13 日に、7 条件を 3 種類の深さで両方式にかけ、全 42 件で期待値と一致しました。
[初期検証の記録](https://github.com/kurochan001/kirimasim-formal-tests/blob/main/docs/validation.ja.md) には、26 件の証拠の検算と、反例 6 件を不具合版と正常版の両方で再生した結果があります。

例えば、IRQ の優先順位を誤った回路では、サンプル 2 で初めて違反が起きます。深さ 2 で調べるのはサンプル 0・1 までです。深さを 3 にすると、この反例を確認できます。

**フォークの回帰試験**では、[2026 年 12 月 14 日の main の CI](https://github.com/kurochan001/kirimasim-formal/actions/runs/49179240477) で、[仮定の境界試験](kirima/boundaries.py) や上流の同期処理を含む 39 件が成功しました。
次の CLI の課題は「最初から仮定が矛盾する場合」と「サンプル 0 だけ仮定を満たせる場合」の区別です。どちらも現在は `assumption_depth_raw` が 0 になり得ます。[開発引き継ぎ](HANDOFF.md) に再現条件を記載しています。

## ビルドと実行

Linux x86-64 で [Rust 1.100.0](rust-toolchain.toml)、C++17 コンパイラー、Make、Tcl 8.6 の開発ファイル、Python 3.12 以上 を使います。
[ビルド手順](kirima/README.ja.md) に従って CaDiCaL と CLI をビルドした後、リポジトリ直下で次のコマンドを実行します。

```bash
out=$(mktemp -d)
target/release/kirimasim-formal reg1 4 kirima/reg1.sv "$out/run"
cat "$out/run/report.json"
```

[1 レジスタの例](kirima/reg1.sv) では、サンプル 0〜3 を検査します。`ap_capture` と `ap_clear` は `BOUNDED_SAFE`、`cp_one` は `COVERED`、終了値は 0 です。

引数は `TOP DEPTH SOURCE.sv NEW_DIR` の順です。深さは 2〜256 サンプルです。信頼できる自己完結した SV ファイルを使い、単一トップ、`posedge clk`、明示ラベル付きプロパティを指定します。初期条件は設計に記述します。出力先は新規ディレクトリに限ります。`informal` と `kirimasim-formal` は同じディレクトリに置きます。

結果には `counts[2].cp` のようにトップ名を除いた階層を残します。[誤判定](https://github.com/kurochan001/kirimasim-formal/issues/10)を避けるため、generate の制御式に `inside`、`==?`、`!=?` がある場合は入力エラーで停止します。

## 結果の見方

| 終了値 | 結果 | 確認すること |
| --- | --- | --- |
| 0 | `BOUNDED_SAFE` または `COVERED` | 指定範囲で違反がなく、必須の cover にすべて到達しました。 |
| 1 | `FAILED` | 違反したプロパティの `sample` と、対応する VCD を確認します。 |
| 2 | `INCONSISTENT` または入力不備 | 指定した深さまで仮定を満たす経路がないか、入力や検査対象に問題があります。経路が途切れる前に見つかった反例は個別に残ります。 |
| 3 | 実行・証拠の異常 | ログ、結果の形式、検査対象の不一致や VCD の欠落を確認します。 |
| 4 | `INCONCLUSIVE` | 時間切れや必須 cover の未到達などで、判定が保留されています。 |

[週次更新](.github/workflows/upstream.yml) は、更新があるときに [このフォークの main 宛て](https://github.com/kurochan001/kirimasim-formal/pulls) にだけ PR を作成します。差分と CI を確認してからマージします。

[上流 InFormal の原文](README.md#informal) · [フォーク時点のソース](https://github.com/mayurkubavat/informal/tree/8517a5b2880bf1d5f7178f718ac1c09f40b1144a) · [ライセンス](LICENSE) · [NOTICE](NOTICE)
