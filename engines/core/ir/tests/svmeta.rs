use informal_ir::{
    PartitionMeta, PhaseHint, PhaseKind, RelPredKind, RelationalPred, SignalMeta, SignalRole,
    SvMeta, SvMetaError, SymmetryGroup, SymmetryKind, TaintRoots, SVMETA_SCHEMA_V1,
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
