# RFC-003: `DiffRepair` — Semantic-Diff Invariant Repair Across RTL Commits

- **Status:** Implemented (`v0.3.0-dev`, `engines/meta/repair/`)
- **Target Release:** `v0.3.0`
- **Crate / Path:** `informal-repair` (`engines/meta/repair/`)
- **CLI / Paper ID:** `repair` (`DiffRepair`)
- **Depends on:** [RFC-000](RFC-000-svmeta-and-engine-layout.md) (`svmeta/v1` canonical signal paths), `informal-cert`, `informal-session::proof_core`

---

## 1. Problem Statement

Today, `INFORMAL_INV_STORE` caches invariants keyed by raw AIG latch indices and whole-design hashes. Any minor RTL edit (adding a debug counter, fixing a stall condition, tweaking a CSR field) changes latch numbering and invalidates the entire proof cache — turning a 30-minute signoff proof into a 30-minute cold rerun on every pull request.

---

## 2. Design

### 2.1 Canonical Path-Keyed Invariant Serialization
- Alongside raw AIG certificates, persist proven inductive invariants in a compact **path-keyed format** (`*.svinv.json.zst`) where each clause literal is addressed by `(canonical_sv_path, bit_index, polarity)` from `svmeta/v1` instead of volatile AIG gate/latch IDs.
- Store per-clause metadata (property name, commit SHA, cone hash) so unrelated modules can share invariants across PRs and CI runners.

### 2.2 Millisecond Maximal-Inductive-Subset Filter (Houdini Replay)
When verifying a modified RTL revision:
1. **Symbol mapping:** Map each stored clause from old `(sv_path, bit)` onto the new lowered AIG latches. Drop any clause referencing deleted or width-changed signals cleanly.
2. **Fast Houdini / cert-replay filtering:** Generalize `crates/informal-session/src/proof_core.rs` into `informal-repair::filter_inductive`:
   - Check $I_{\text{new}} \implies C$ and drop clauses violated at init.
   - Run an incremental SAT fixpoint loop over $C \wedge T_{\text{new}} \implies c'$ (with a tight wall-clock cap, default 5–15 s) to retain the **maximal inductive subset** $C^* \subseteq C$ that still holds on the edited RTL (typically 85–95% of clauses on localized diffs).
3. **Seed `informal-ic3` / `informal-kind`:** Inject verified $C^*$ into IC3's $F_\infty$ (and `LemmaHub`) and optionally queue broken-cone clauses as weakened candidate lemmas, so IC3 only needs to repair the diff cone.

---

## 3. Soundness & Certification

- **Zero trust in cached artifacts:** Every retained clause in $C^*$ is proved inductive on the *new* un-preprocessed (or map-verified) transition relation before entering $F_\infty$.
- The final proof passes the exact same `informal-cert` TCB check and Certifaiger export as a cold run. Corrupted or stale caches can only degrade to a cold proof — never produce an unsound verdict.

---

## 4. Verification & Benchmark Exit Criteria

1. Multi-revision SV mutation benchmark (20 real-world edit patterns: adding pipeline stage, adding CSR, changing FSM branch, bugfix in sibling block, renaming internal wire).
2. **Target:** `>= 80%` clause retention and `>= 3x` median proof-time reduction on localized RTL edits compared to cold `ic3-mt`, with `0` soundness regressions and `100%` Certifaiger pass rate.
3. Wired into `informal shell` proof cache (`--inv-cache <dir>`) and CI recipes in [CI & Batch Flows](../integration/ci-and-batch.md).
