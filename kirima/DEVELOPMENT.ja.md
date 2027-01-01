# kirimasim-formal の開発と上流の取り込み

[オープンソースツールと認められた用途](../docs/OPEN_SOURCE_TOOLS.ja.md)

このリポジトリの `main` は kirimasim シリーズ向けの安定版です。上流は [mayurkubavat/informal](https://github.com/mayurkubavat/informal)、フォークは [kurochan001/kirimasim-formal](https://github.com/kurochan001/kirimasim-formal) です。初回の分岐点は `8517a5b` です。取り込み済みの上流コミットは次の手順で確認できます。

```bash
git remote -v
# upstream が未登録のときだけ実行します。
git remote add upstream https://github.com/mayurkubavat/informal.git
git fetch origin main
git fetch upstream main
git merge-base origin/main upstream/main
git log --oneline origin/main..upstream/main
```

## 変更の切り分け

| 変更の種類 | 分岐元とブランチ例 | PR の送り先 |
|---|---|---|
| 独自 CLI、JSON、UNR やエディターとの連携 | `origin/main` → `feature/report` | このフォークの `main` |
| 独自 CLI の判定や出力の修正 | `origin/main` → `fix/cover-report` | このフォークの `main` |
| 上流でも再現する不具合 | `upstream/main` → `upstream-fix/assume` | 上流に提案する場合だけ InFormal の `main` |
| 上流の更新 | 上流の対象コミットを `sync/upstream-<短縮SHA>` に固定 | このフォークの `main` |

リモートへの送信は自分のフォークの `origin` に限定します。GitHub の PR 作成画面では宛先リポジトリも確認します。CLI の処理は [追加バイナリ](../crates/informal-cli/src/bin/kirimasim-formal.rs)、例や試験は [kirima/](./) に集めます。上流の実装に触れる修正は独立したコミットにします。

### 不具合の調査

1. 公開できる小さな SV を作ります。クロック、初期状態、ラベル、深さ、期待した反例時点を固定します。
2. 追加 CLI と、出力された `run.tcl` を使った素の `informal` を比較します。同じ入力を取り込み済みの上流版と最新の上流版でも確認します。自分で作成した信頼できる Tcl のみ実行します。
3. `raw.json` と Tcl の台帳が正しく、`report.json` だけ違うならフォーク側から調べます。誤った SAFE / UNSAFE は最優先で切り分け、修正前に失敗する試験を残します。未対応の構文や仕様の曖昧さは区別します。
4. 上流への報告・提案は [貢献手順](../CONTRIBUTING.md) に従います。小規模な修正を超える場合は先に相談します。PR 前は `scripts/check.sh`、エンジン変更時は HWMCC'24 指定サンプルの判定不一致 0 件も必要です。初回のマージに必要な [CLA](../CLA.md) は権利者が内容を確認して判断します。
5. 緊急の先行適用にはフォークの修正ブランチで `git cherry-pick -x <修正SHA>` を使い、対応する上流 PR と先行適用の理由を記録します。上流で採用されたら二重適用がないか確認します。

公開 Issue には業務 RTL、波形、フルログ、環境固有のパスを含めません。脆弱性は [SECURITY.md](../SECURITY.md) に従います。

## 更新の確認とマージ

毎週月曜 08:17（日本時間、開始が遅れる場合があります）に `Propose InFormal update` が上流の main と履歴を比較します。手動実行は Actions からこのフォークの main を選びます。更新があればフォーク内だけに PR を作成します。自動承認・自動マージは行いません。

- 取り込み済み、レビュー中の同期 PR がある場合、同じ更新の PR を一度閉じた場合は新規作成を省きます。次の更新はレビュー後の次回実行で確認します。
- 上流のワークフローに差分がある場合は停止します。内容と権限を人が確認してから手動で取り込みます。既存ブランチの先端が違う場合も上書きしません。
- 競合したら同期ブランチに `origin/main` をマージして解決します。独自 CLI、既定の実行対象、LICENSE と NOTICE、依存の固定、Tcl と JSON の互換性を確認します。
- PR の差分と統合結果を確認し、回帰試験が成功してから **Create a merge commit** を使います。Squash や Rebase では上流のコミットが祖先として残らず、同じ更新が再提案されることがあります。

### 手動で更新を提案する場合

```bash
git fetch origin main
git fetch upstream main
git log --oneline origin/main..upstream/main
# 未取り込みがあり、対象の同期 PR がないときに実行します。
branch="sync/upstream-$(git rev-parse --short=12 upstream/main)"
git switch --no-track -c "$branch" upstream/main
git push -u origin "$branch"
gh pr create --repo kurochan001/kirimasim-formal --base main --head "$branch" \
  --title "Sync InFormal at $(git rev-parse --short=12 HEAD)" \
  --body "Review the upstream diff and run the fork regression before merging."
```

PR の head は上流そのものです。独自 CLI を含む統合結果は、作業中の変更がない別の作業ツリーで試します。

```bash
git worktree add --detach ../formal-check origin/main
cd ../formal-check
git merge --no-commit --no-ff "origin/$branch"
# 競合があればここで止め、解決後に検査します。
python3 -m unittest discover -s kirima -p 'test_*.py' -v
bash kirima/check.sh
```

## 検査と GitHub の設定

[ビルド手順](README.ja.md) で単体 CaDiCaL を用意し、`INFORMAL_CADICAL_DIR` を絶対パスで設定します。上記の Python 試験は外部に書き込まずに同期の分岐を検査します。`bash kirima/check.sh` はリリースビルド、CLI 単体試験、実プロセスの回帰、サンプル境界、上流 BMC の反例再検証と仮定検査を実行します。上流の全エンジンや UI を対象とする試験は別途実行します。

- [General](https://github.com/kurochan001/kirimasim-formal/settings) の Features で Issues を有効にすると、フォーク固有の不具合を管理できます。
- [Actions](https://github.com/kurochan001/kirimasim-formal/actions) でワークフローを有効にします。[Actions 設定](https://github.com/kurochan001/kirimasim-formal/settings/actions) では週次 PR の作成に **Allow GitHub Actions to create and approve pull requests** が必要です。既定のトークン権限は読み取りのままで構いません。同期ジョブだけがブランチ作成と PR 作成に必要な書き込み権限を要求します。個別の PAT は使いません。
- `Fork regression` は main 宛て PR の統合結果と main への push、手動実行が対象です。自動作成 PR で実行承認が表示された場合は、差分を確認後に **Approve workflows to run** を選びます。未実行を成功扱いにしません。同期 PR 作成が権限エラーで失敗した場合は設定を確認して再実行します。
