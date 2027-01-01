# Approved open-source tools and uses for kirimasim-formal

[日本語](OPEN_SOURCE_TOOLS.ja.md) · [README](../README.md) · [AI policy](../AI_POLICY.md)

This list covers the Kirima fork’s batch interface. A bounded result holds for the stated depth and assumptions. Upstream engine options do not automatically apply to this interface.

The table distinguishes minimum requirements (≥), pinned versions and examples of tested configurations. Use each tool only for the purpose shown.

| Tool | Approved use | Conditions and limits | Evidence |
| --- | --- | --- | --- |
| InFormal, svlang, CaDiCaL | Read SystemVerilog and run bounded checks through the upstream shell. | Use the fork build instructions and pinned dependencies. Record the property, assumptions, depth and trace. | [README](../README.md) · [Fork guide (JA)](../kirima/README.ja.md) |
| kirimasim-formal-tests, kirimasim | Compare the checkers on shared cases and replay counterexamples. | Use independent expectations. Record the checker revisions and sample at which a failure occurs. | [README](../README.md) |
| Rust, Cargo, Tcl, Python ≥ 3.12, unittest | Build and test the fork CLI and check the upstream boundary. | Use the selected Rust toolchain and lockfile. Keep the upstream contribution and attribution rules. | [rust-toolchain.toml](../rust-toolchain.toml) · [fork-ci.yml](../.github/workflows/fork-ci.yml) · [Contributing](../CONTRIBUTING.md) |

## Other uses and source access

For an unlisted tool or a different use, [ask the maintainers](https://github.com/kurochan001/kirimasim-formal/issues/new/choose) first. Include the name, version, purpose and proposed evidence. Prior use in CI does not qualify a result as an expected value.

Running a tool grants no permission to inspect or port its source. Keep GPL or LGPL source out of implementation sessions. Follow the [commercial EDA restrictions and approval process](../AI_POLICY.md).

Preserve the [upstream contribution rules](../CONTRIBUTING.md) and attribution.
