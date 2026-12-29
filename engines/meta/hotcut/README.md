# `informal-hotcut` (`HotCut`)

Hot-cut CEGIS helper-lemma synthesis and diverse CEX clustering for environment debugging ([RFC-008](../../../docs/rfcs/RFC-008-hotcut-and-polysec.md)).

## Overview

`HotCut` addresses the two most common human-in-the-loop FPV blockers:

1. **Missing helper invariants (`hotcut` + `cegis`):** Ranks internal RTL latches by frequency across recurring IC3 CTI cubes (the **hot cut**), synthesizes candidate helper invariants (`const`, `mutex`, `implies`, `equiv`) over those top registers, computes the maximal inductive subset via Houdini, independently certifies init + consecution, and feeds proven helper cubes into `Ic3::assume_invariant`.
2. **Missing environment `assume`s (`cex_cluster`):** Samples multiple *diverse* counterexamples at the shortest failure depth (blocking prior primary-input trajectories across BMC queries), replays every trace on the un-preprocessed AIG, and extracts the minimal common interface-port violation (e.g. `!(valid && !ready)` or `!illegal_op`) as candidate `assume` proposals — **never auto-applied**.

## Quick Example

```bash
cargo run -p informal-hotcut --example hotcut_demo
```
