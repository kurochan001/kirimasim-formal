use super::*;
use crate::prep::prepare_ctx_fold;
use informal_engine::{CheckRequest, ModelFormat};

#[test]
fn codec_round_trips_positive_complemented_and_constant_latches() {
    let mut aig = Aig::new();
    let l0 = aig.latch(informal_aig::Init::Zero);
    let l1 = aig.latch(informal_aig::Init::Zero);
    let k0 = LatchKey::symbol("cnt", 0);
    let k1 = LatchKey::symbol("cnt", 1);
    let k2 = LatchKey::symbol("const_bit", 0);
    let k3 = LatchKey::symbol("dropped", 0);
    let codec = LatchCodec {
        p_latch_vars: [var(l0), var(l1)].into_iter().collect(),
        // k0 -> l0 (pos), k1 -> !l1 (neg), k2 -> FALSE, k3 -> absent
        rev: [
            (var(l0), (k0.clone(), false)),
            (var(l1), (k1.clone(), true)),
        ]
        .into_iter()
        .collect(),
        fwd: [(k0.clone(), l0), (k1.clone(), neg(l1)), (k2.clone(), FALSE)]
            .into_iter()
            .collect(),
    };

    // Blocked cube `[l0, l1]` means `!(l0 & l1)` = `!k0 \/ k1`.
    let cube = vec![l0, l1];
    let cl = codec.encode_cube(&cube).unwrap();
    assert_eq!(cl, vec![(k0.clone(), true), (k1.clone(), false)]);
    let back = codec.decode_clause(&cl).unwrap();
    assert_eq!(back, cube);

    // Clause mentioning constant FALSE literal (k2 positive) drops it cleanly.
    let with_false = vec![(k0.clone(), true), (k2.clone(), false)];
    assert_eq!(codec.decode_clause(&with_false).unwrap(), vec![l0]);

    // Clause mentioning constant TRUE literal (!k2) is tautological -> None.
    let with_true = vec![(k0.clone(), true), (k2, true)];
    assert!(codec.decode_clause(&with_true).is_none());

    // Clause mentioning dropped latch (k3 absent from COI) -> None.
    let with_dropped = vec![(k0, true), (k3, false)];
    assert!(codec.decode_clause(&with_dropped).is_none());
}

#[test]
fn hub_bridge_validates_inductive_and_rejects_false_clauses() {
    if informal_sat::Cadical::signature().is_none() {
        return;
    }
    // 3-bit wrapping counter 0..=5, bad == 7.
    let btor = "\
1 sort bitvec 3
2 sort bitvec 1
3 zero 1
4 state 1 cnt
5 init 1 4 3
6 one 1
7 add 1 4 6
8 constd 1 5
9 eq 2 4 8
10 ite 1 9 3 7
11 next 1 4 10
12 constd 1 7
13 eq 2 4 12
14 bad 13
";
    let dir = std::env::temp_dir().join(format!("informal-hub-unit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("cnt.btor2");
    std::fs::write(&path, btor).unwrap();
    let req = CheckRequest::new(path, ModelFormat::Btor2, Duration::from_secs(10));
    let hub = Arc::new(LemmaHub::new());
    let ctx = RunContext::new(req.timeout).with_lemma_hub(hub.clone());
    let p = prepare_ctx_fold(&req, &ctx, false).unwrap();
    assert_eq!(p.latches.len(), 3);

    let bits: Vec<Lit> = p.latches.iter().map(|l| l.lit).collect();
    let val_cube = |v: u32| -> ic3::Cube {
        let mut c: Vec<Lit> = (0..3)
            .map(|i| {
                if (v >> i) & 1 == 1 {
                    bits[i]
                } else {
                    neg(bits[i])
                }
            })
            .collect();
        c.sort_unstable();
        c
    };

    // Publisher A injects two TRUE mutually inductive cubes (not 6, not 7)
    // AND one FALSE cube (not 3, reachable at step 3!).
    let pub_a = HubBridge::new(&p, &ctx, "pub-a").unwrap();
    let added = pub_a.publish_standing(&[val_cube(6), val_cube(7), val_cube(3)]);
    assert_eq!(added, 3);

    // Receiver B validates via Houdini: MUST accept {6, 7} and REJECT {3}!
    let (bridge_b, accepted) = seed_from_hub(&p, &ctx, "recv-b");
    assert!(bridge_b.is_some());
    let mut got = accepted;
    got.sort();
    let mut want = vec![val_cube(6), val_cube(7)];
    want.sort();
    assert_eq!(got, want);
    let st = hub.stats();
    assert_eq!(st.published_standing, 3);
    assert_eq!(st.accepted, 2);
    assert_eq!(st.rejected, 1);
}

#[test]
fn ic3_frame_import_opt_in_rejects_false_frame_clauses() {
    if informal_sat::Cadical::signature().is_none() {
        return;
    }
    // Input-enabled 4-bit counter hitting 5 at depth 5.
    let btor = "\
1 sort bitvec 4
2 sort bitvec 1
3 zero 1
4 one 1
5 state 1 cnt
6 init 1 5 3
7 input 2 en
8 add 1 5 4
9 ite 1 7 8 5
10 next 1 5 9
11 constd 1 5
12 eq 2 5 11
13 bad 12
";
    let dir = std::env::temp_dir().join(format!("informal-hub-frames-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("cnt5.btor2");
    std::fs::write(&path, btor).unwrap();
    let req = CheckRequest::new(path, ModelFormat::Btor2, Duration::from_secs(10));
    let hub = Arc::new(LemmaHub::new());
    let ctx = RunContext::new(req.timeout).with_lemma_hub(hub.clone());
    let p = prepare_ctx_fold(&req, &ctx, false).unwrap();

    // Inject two FALSE frame clauses at level 8: blocking Init (0) and step-1 state (1).
    let adv = hub.next_publisher_id();
    let sym = |b: u32| LatchKey::symbol("cnt", b);
    hub.publish_batch(vec![
        SharedLemma {
            design_hash: p.design_hash,
            property_hash: p.property_hash,
            scope: LemmaScope::Frame {
                level: 8,
                folded: None,
            },
            clause: vec![
                (sym(0), false),
                (sym(1), false),
                (sym(2), false),
                (sym(3), false),
            ],
            source: "adv".into(),
            publisher_id: adv,
        },
        SharedLemma {
            design_hash: p.design_hash,
            property_hash: p.property_hash,
            scope: LemmaScope::Frame {
                level: 8,
                folded: None,
            },
            clause: vec![
                (sym(0), true),
                (sym(1), false),
                (sym(2), false),
                (sym(3), false),
            ],
            source: "adv".into(),
            publisher_id: adv,
        },
    ]);

    // Attach bridge with frame import explicitly enabled and verify both false frames are rejected.
    let bridge = HubBridge::new(&p, &ctx, "ic3-test")
        .unwrap()
        .with_frame_import(true);
    let c = ctx.clone();
    let mut runner = ic3::Ic3::new(&p, Box::new(move || solver(&c))).unwrap();
    runner.attach_hub(bridge);
    assert_eq!(
        runner.check(&ctx),
        informal_engine::Verdict::Unsafe { depth: Some(5) }
    );
    assert_eq!(hub.stats().accepted, 0);
    assert_eq!(hub.stats().rejected, 2);
}

#[test]
fn expand_circuit_and_pure_state_bads_produce_latch_clauses_and_skip_mealy() {
    let mut g = Aig::new();
    let inp = g.input();
    let a = g.latch(informal_aig::Init::Zero);
    let b = g.latch(informal_aig::Init::Zero);
    let pure_bad = g.and(a, neg(b));
    let mealy_bad = g.and(a, inp);
    g.bads = vec![pure_bad, mealy_bad];

    // Pure-state `!(a & !b)` expands to `[!a, b]`; Mealy bad touching `inp` is skipped.
    let mut expected_bad = vec![neg(a), b];
    expected_bad.sort_unstable();
    assert_eq!(expand_pure_state_safe_bads(&g, 16), vec![expected_bad]);

    // Circuit clause with negated aux_and `!(a & b)` expands to `[!a, !b]`,
    // and positive aux_and `(a & b)` splits into `[[a], [b]]`.
    let aux_lit = 2 * g.nodes.len() as Lit;
    let aux_ands = vec![(a, b)];
    let expanded =
        expand_circuit_clauses_to_latches(&g, &aux_ands, &[vec![neg(aux_lit)], vec![aux_lit]], 16);
    let mut na_nb = vec![neg(a), neg(b)];
    na_nb.sort_unstable();
    assert!(expanded.contains(&na_nb));
    assert!(expanded.contains(&vec![a]));
    assert!(expanded.contains(&vec![b]));
}

#[test]
fn expand_shared_30_layer_dag_and_wide_clause_are_strictly_bounded() {
    // 1. 30-layer shared pure-state AND DAG (`n_a = raw_and(prev_a, prev_b)` and
    //    alternating negated-input NOR/AND layers) would expand to 2^30 literals/clauses
    //    without step + literal-width caps. Both helpers must return immediately.
    let mut dag = Aig::new();
    let l0 = dag.latch(informal_aig::Init::Zero);
    let l1 = dag.latch(informal_aig::Init::Zero);
    let l2 = dag.latch(informal_aig::Init::Zero);
    let l3 = dag.latch(informal_aig::Init::Zero);
    let mut pa = dag.raw_and(l0, l1);
    let mut pb = dag.raw_and(l2, l3);
    for layer in 0..30 {
        let (na, nb) = if layer % 2 == 0 {
            (dag.raw_and(pa, pb), dag.raw_and(pb, pa))
        } else {
            (dag.raw_and(neg(pa), neg(pb)), dag.raw_and(neg(pb), neg(pa)))
        };
        pa = na;
        pb = nb;
    }
    dag.bads = vec![pa];
    let t0 = Instant::now();
    let dag_bads = expand_pure_state_safe_bads(&dag, 64);
    assert!(dag_bads.len() <= 64);
    assert!(
        t0.elapsed() < Duration::from_secs(1),
        "30-layer bad DAG expansion took {:?}",
        t0.elapsed()
    );

    let base = dag.nodes.len();
    let mut aux_ands = vec![(l0, l1), (l2, l3)];
    for layer in 0..30 {
        let la = 2 * (base + 2 * layer) as Lit;
        let lb = 2 * (base + 2 * layer + 1) as Lit;
        if layer % 2 == 0 {
            aux_ands.push((la, lb));
            aux_ands.push((lb, la));
        } else {
            aux_ands.push((neg(la), neg(lb)));
            aux_ands.push((neg(lb), neg(la)));
        }
    }
    let top_aux = 2 * (base + aux_ands.len() - 1) as Lit;
    let t1 = Instant::now();
    let dag_aux = expand_circuit_clauses_to_latches(&dag, &aux_ands, &[vec![neg(top_aux)]], 64);
    assert!(dag_aux.len() <= 64);
    assert!(
        t1.elapsed() < Duration::from_secs(1),
        "30-layer aux_ands DAG expansion took {:?}",
        t1.elapsed()
    );

    // 2. Wide 70-latch conjunction exceeds MAX_EXPAND_LITS (64) on the negated path
    //    and is dropped cleanly without blowing up.
    let mut wide = Aig::new();
    let mut acc = wide.latch(informal_aig::Init::Zero);
    for _ in 0..70 {
        let li = wide.latch(informal_aig::Init::Zero);
        acc = wide.raw_and(acc, li);
    }
    wide.bads = vec![acc];
    assert!(
        expand_pure_state_safe_bads(&wide, 64).is_empty(),
        "71-literal negated conjunction must be dropped cleanly by MAX_EXPAND_LITS"
    );
}

#[test]
fn symbol_keyed_hub_exchanges_lemmas_across_shifted_coi_latch_indices() {
    if informal_sat::Cadical::signature().is_none() {
        return;
    }
    // Property 0's COI has `[aux_a (4 bits), cnt (3 bits)]`, so `cnt` is at latch indices 4..7.
    let prop0 = "\
1 sort bitvec 4
2 sort bitvec 3
3 sort bitvec 1
4 zero 1
5 state 1 aux_a
6 init 1 5 4
7 input 1 in_a
8 xor 1 5 7
9 next 1 5 8
10 zero 2
11 one 2
12 state 2 cnt
13 init 2 12 10
14 add 2 12 11
15 constd 2 5
16 eq 3 12 15
17 ite 2 16 10 14
18 next 2 12 17
19 constd 2 7
20 eq 3 12 19
21 slice 3 5 0 0
22 and 3 20 21
23 bad 22
";
    // Property 1's COI has `[cnt (3 bits), aux_b (2 bits)]`, so `cnt` is at latch indices 0..3!
    // Latch indices are completely shifted AND `aux_a` is absent from prop1's COI!
    let prop1 = "\
1 sort bitvec 3
2 sort bitvec 2
3 sort bitvec 1
4 zero 1
5 one 1
6 state 1 cnt
7 init 1 6 4
8 add 1 6 5
9 constd 1 5
10 eq 3 6 9
11 ite 1 10 4 8
12 next 1 6 11
13 zero 2
14 state 2 aux_b
15 init 2 14 13
16 input 2 in_b
17 xor 2 14 16
18 next 2 14 17
19 constd 1 6
20 eq 3 6 19
21 slice 3 14 0 0
22 and 3 20 21
23 bad 22
";
    let dir = std::env::temp_dir().join(format!("informal-hub-shift-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p0_path = dir.join("prop0.btor2");
    let p1_path = dir.join("prop1.btor2");
    std::fs::write(&p0_path, prop0).unwrap();
    std::fs::write(&p1_path, prop1).unwrap();

    let hub = Arc::new(LemmaHub::new());
    let req0 = CheckRequest::new(p0_path, ModelFormat::Btor2, Duration::from_secs(10));
    let req1 = CheckRequest::new(p1_path, ModelFormat::Btor2, Duration::from_secs(10));
    let ctx = RunContext::new(Duration::from_secs(10)).with_lemma_hub(hub.clone());

    let prep0 = prepare_ctx_fold(&req0, &ctx, false).unwrap();
    let prep1 = prepare_ctx_fold(&req1, &ctx, false).unwrap();
    assert_ne!(
        prep0.design_hash, prep1.design_hash,
        "differently pruned COIs must have distinct design_hashes"
    );

    // Publish standing invariants from prop0:
    //  - Two true mutually inductive cubes over `cnt` (`!(cnt == 6)`, `!(cnt == 7)`)
    //  - One cube touching `aux_a[0]` (absent from prop1; must be safely skipped, NOT mis-mapped to cnt[0]!)
    let codec0 = LatchCodec::from_prepared(&prep0);
    let cnt_cube0 = |v: u32| -> ic3::Cube {
        let mut c: Vec<Lit> = (0..3u32)
            .map(|b| {
                let l = codec0.fwd[&LatchKey::symbol("cnt", b)];
                if (v >> b) & 1 == 1 {
                    l
                } else {
                    neg(l)
                }
            })
            .collect();
        c.sort_unstable();
        c
    };
    let aux_a0 = codec0.fwd[&LatchKey::symbol("aux_a", 0)];
    let pub0 = HubBridge::new(&prep0, &ctx, "prop0").unwrap();
    let added = pub0.publish_standing(&[cnt_cube0(6), cnt_cube0(7), vec![aux_a0]]);
    assert_eq!(added, 3);

    // Receiver on prop1 (where `cnt` sits at latch indices 0..3 instead of 4..7!)
    // MUST cleanly adopt `!(cnt == 6)` and `!(cnt == 7)` and safely skip `aux_a[0]`.
    let (_, accepted) = seed_from_hub(&prep1, &ctx, "prop1");
    assert_eq!(
        accepted.len(),
        2,
        "prop1 must adopt both cnt invariants despite shifted latch indices: {accepted:?}"
    );
    let codec1 = LatchCodec::from_prepared(&prep1);
    let mut want1: Vec<ic3::Cube> = [6u32, 7u32]
        .into_iter()
        .map(|v| {
            let mut c: Vec<Lit> = (0..3u32)
                .map(|b| {
                    let l = codec1.fwd[&LatchKey::symbol("cnt", b)];
                    if (v >> b) & 1 == 1 {
                        l
                    } else {
                        neg(l)
                    }
                })
                .collect();
            c.sort_unstable();
            c
        })
        .collect();
    want1.sort();
    let mut got1 = accepted;
    got1.sort();
    assert_eq!(got1, want1);
    assert_eq!(hub.stats().accepted, 2);
    assert_eq!(hub.stats().rejected, 0);
    let _ = std::fs::remove_dir_all(&dir);
}
