use informal_ir::{
    extract_from_btor2, parse, PartitionMeta, PhaseHint, PhaseKind, RelPredKind, RelationalPred,
    SignalMeta, SignalRole, SvMeta, SvMetaError, SymmetryGroup, SymmetryKind, TaintRoots,
    SVMETA_SCHEMA_V1,
};

#[test]
fn svmeta_round_trips_and_verifies_model_hash() {
    let model_bytes = b"1 sort bitvec 4\n2 state 1 wr_ptr_q\n";
    let mut meta = SvMeta::new("rob_top").with_model_bytes(model_bytes);
    meta.signals.push(SignalMeta {
        path: "rob_top.u_fifo.wr_ptr_q".into(),
        btor_sid: Some(2),
        aig_latches: vec![0, 1, 2, 3],
        width: 4,
        role: SignalRole::Pointer,
    });
    meta.symmetries.push(SymmetryGroup {
        kind: SymmetryKind::Cyclic,
        scope: "rob_top.entries_q".into(),
        count: 4,
        generators: vec![vec![1, 2, 3, 0]],
        slot_btor_sids: vec![vec![10], vec![11], vec![12], vec![13]],
    });
    meta.partitions = PartitionMeta {
        control_sids: vec![5, 6],
        datapath_sids: vec![2, 3],
        relational_preds: vec![RelationalPred {
            kind: RelPredKind::Eq,
            lhs_sid: 2,
            rhs_sid: 3,
            aux_sid: None,
            aig_lit: Some(42),
        }],
    };
    meta.phases.push(PhaseHint {
        path: "rob_top.init_done_q".into(),
        btor_sid: 7,
        kind: PhaseKind::Monotone0To1,
        max_bound_hint: Some(16),
    });
    meta.taint_roots = TaintRoots {
        x_sources: vec![20],
        secret_sids: vec![30],
        reachable_latch_ids: vec![0, 1, 2, 3],
    };

    let json = meta.to_json_pretty().expect("serialize");
    let decoded = SvMeta::from_json(&json).expect("deserialize");
    assert_eq!(decoded, meta);
    assert_eq!(decoded.schema, SVMETA_SCHEMA_V1);
    assert!(decoded.verify_model_bytes(model_bytes).is_ok());
    assert!(matches!(
        decoded.verify_model_bytes(b"different"),
        Err(SvMetaError::ModelHashMismatch { .. })
    ));
    assert_eq!(
        decoded
            .signals_by_path()
            .get("rob_top.u_fifo.wr_ptr_q")
            .unwrap()
            .width,
        4
    );
}

#[test]
fn svmeta_rejects_bad_schema_and_non_bijective_symmetry() {
    let bad_schema = r#"{"schema":"svmeta/v99","top":"t"}"#;
    assert!(matches!(
        SvMeta::from_json(bad_schema),
        Err(SvMetaError::UnsupportedSchema(_))
    ));

    let mut meta = SvMeta::new("cam");
    meta.symmetries.push(SymmetryGroup {
        kind: SymmetryKind::Symmetric,
        scope: "cam.slots".into(),
        count: 3,
        generators: vec![vec![0, 0, 2]],
        slot_btor_sids: vec![],
    });
    assert!(matches!(meta.validate(), Err(SvMetaError::Invalid(_))));
}

#[test]
fn svmeta_rejects_trivial_periodic_phase() {
    let mut meta = SvMeta::new("clk_div");
    meta.phases.push(PhaseHint {
        path: "clk_div.ph".into(),
        btor_sid: 1,
        kind: PhaseKind::Periodic { period: 1 },
        max_bound_hint: None,
    });
    assert!(matches!(meta.validate(), Err(SvMetaError::Invalid(_))));
}

#[test]
fn extract_from_btor2_detects_symmetries_partitions_phases_and_taint() {
    let btor = "\
1 sort bitvec 1
2 sort bitvec 8
3 zero 1
4 one 1
5 zero 2
6 input 1 trigger
7 state 1 top.init_done_q
8 init 1 7 3
9 or 1 7 6
10 next 1 7 9
11 state 2 top.wr_ptr_q
12 init 2 11 5
13 state 2 top.rd_ptr_q
14 init 2 13 5
15 eq 1 11 13
16 add 2 11 13
17 next 2 11 16
18 state 1 top.slot[0].valid
19 init 1 18 3
20 state 1 top.slot[1].valid
21 init 1 20 3
22 state 1 top.slot[2].valid
23 init 1 22 3
24 state 1 top.uninit_x_q
25 state 1 top.sink_q
26 init 1 25 3
27 next 1 25 24
";
    let model = parse(btor).expect("valid btor2");
    let meta = extract_from_btor2("top", &model, btor.as_bytes());
    meta.validate().expect("valid extracted svmeta");

    // Monotone 0 -> 1 phase register detected.
    assert_eq!(meta.phases.len(), 1);
    assert_eq!(meta.phases[0].path, "top.init_done_q");
    assert_eq!(meta.phases[0].kind, PhaseKind::Monotone0To1);

    // Indexed 3-slot symmetry group detected with rotation + swap generators.
    assert_eq!(meta.symmetries.len(), 1);
    assert_eq!(meta.symmetries[0].scope, "top.slot");
    assert_eq!(meta.symmetries[0].count, 3);
    assert_eq!(meta.symmetries[0].generators.len(), 2);

    // Datapath pointers & relational predicate detected.
    assert!(meta.partitions.datapath_sids.contains(&11));
    assert!(meta.partitions.datapath_sids.contains(&13));
    assert!(meta
        .partitions
        .relational_preds
        .iter()
        .any(|p| p.kind == RelPredKind::Eq && p.lhs_sid == 11 && p.rhs_sid == 13));

    // Uninitialized state 24 propagates taint into state 25, not into state 11.
    assert_eq!(meta.taint_roots.x_sources, vec![24]);
    assert!(meta.taint_roots.reachable_latch_ids.contains(&24));
    assert!(meta.taint_roots.reachable_latch_ids.contains(&25));
    assert!(!meta.taint_roots.reachable_latch_ids.contains(&11));
}
