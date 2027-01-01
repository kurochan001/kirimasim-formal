# kirimasim-formal が認めているオープンソースツールと用途

[English](OPEN_SOURCE_TOOLS.md) · [README](../README.ja.md) · [AI 開発方針](../AI_POLICY.ja.md)

この一覧は Kirima フォークのバッチ用インターフェースを対象とします。有界検査の結果は指定した深さと仮定の範囲に限ります。上流のエンジンの選択肢を一律には適用しません。

表では最低要件（≥）、固定版、動作確認例を区別します。ツールは記載した用途に限って使います。

| ツール | 認められている用途 | 利用条件と制限 | 根拠 |
| --- | --- | --- | --- |
| InFormal、svlang、CaDiCaL | SystemVerilog を読み、上流のシェルを通じて有界検査を実行します。 | フォークのビルド手順と固定した依存先を使い、プロパティ、仮定、深さ、トレースを記録します。 | [README](../README.ja.md) · [README](../kirima/README.ja.md) |
| kirimasim-formal-tests、kirimasim | 共通ケースで検査器を照合し、反例を再生します。 | 独立した期待値を使い、検査器の版と失敗したサンプル位置を記録します。 | [README](../README.ja.md) |
| Rust、Cargo、Tcl、Python ≥ 3.12、unittest | フォークの CLI をビルド・テストし、上流との境界を検査します。 | 指定の Rust ツールチェーンとロックファイルを使い、上流の寄稿手順と著者表示を維持します。 | [rust-toolchain.toml](../rust-toolchain.toml) · [fork-ci.yml](../.github/workflows/fork-ci.yml) · [寄稿手順](../CONTRIBUTING.md) |

## 一覧にない用途とソースコードの扱い

一覧にないツールや用途は、名前、版、目的、根拠にしたい情報を添えて事前に[保守者に確認](https://github.com/kurochan001/kirimasim-formal/issues/new/choose)してください。CI で使用した実績だけで、出力を期待値の根拠にはできません。

ツールの実行許可はソースの閲覧や移植の許可を含みません。実装担当には GPL・LGPL のソースを渡しません。[商用 EDA ツールの制限と承認手順](../AI_POLICY.ja.md)に従ってください。

[上流の寄稿手順](../CONTRIBUTING.md)と著者表示を維持してください。
