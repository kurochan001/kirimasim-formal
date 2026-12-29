import { beforeEach, describe, expect, it, vi } from "vitest";
import { fireEvent, render, screen } from "@testing-library/react";
import { ProofDossier } from "./ProofDossier";
import { useWorkbenchStore } from "../store/workbenchStore";
import type { ViewProp } from "../model";

const PROVEN_PROP: ViewProp = {
  name: "p_no_overflow",
  kind: "assert",
  expr: "assert property (@(posedge clk) count <= 4'd15)",
  enabled: true,
  task: "<embedded>",
  status: { status: "proven", engine: "orbit-ic3", ms: 42 },
  vacuity: "non-vacuous",
  stats: {
    wall_ms: 42,
    cpu_ms: 85,
    depth: 7,
    depth_kind: "frames",
    evidence: "inductive invariant",
    invariant_clauses: 14,
    peak_rss_kb: 4096,
    certificate: "/tmp/p_no_overflow.cert.aag",
  },
  proof_core: {
    needed_assumptions: ["a_valid_req"],
    unused_assumptions: [],
    states: ["count", "wr_ptr"],
    inputs: ["push"],
  },
  source: { file: "rtl/fifo.sv", line: 42 },
};

const CEX_PROP: ViewProp = {
  name: "p_grant_mutex",
  kind: "assert",
  expr: "assert property (@(posedge clk) $onehot0(gnt))",
  enabled: true,
  task: "<embedded>",
  status: { status: "cex", engine: "bmc", depth: 5, ms: 12 },
  trace: "cex_grant.vcd",
  source: { file: "rtl/arb.sv", line: 19 },
};

describe("ProofDossier & Focus Mode store", () => {
  beforeEach(() => {
    window.localStorage.clear();
    useWorkbenchStore.setState({ layoutPreset: "triage", focusMode: "triage" });
  });

  it("renders Warm Archival Proof Dossier with Certifaiger, vacuity, proof core, and source link", () => {
    const onOpenSource = vi.fn();
    const onOpenSchematic = vi.fn();

    render(
      <ProofDossier
        prop={PROVEN_PROP}
        fileName="fifo.sv"
        srcPath="rtl/fifo.sv"
        focusLine={42}
        idle={true}
        onProveSelected={() => {}}
        onOpenTrace={() => {}}
        onOpenSchematic={onOpenSchematic}
        onOpenSource={onOpenSource}
        onExplainCex={() => {}}
      />,
    );

    expect(screen.getByTestId("proof-dossier")).toBeInTheDocument();
    expect(screen.getByTestId("dossier-engine")).toHaveTextContent("orbit-ic3");
    expect(screen.getByTestId("dossier-cert-badge")).toHaveTextContent("Certifaiger");
    expect(screen.getByTestId("dossier-vacuity-badge")).toHaveTextContent("non vacuous");
    expect(screen.getByTestId("dossier-proof-core")).toHaveTextContent("1 assume (a_valid_req)");
    expect(screen.getByTestId("dossier-proof-core")).toHaveTextContent("2 states");

    fireEvent.click(screen.getByRole("button", { name: "fifo.sv:42" }));
    expect(onOpenSource).toHaveBeenCalledTimes(1);

    fireEvent.click(screen.getByRole("button", { name: "Schematic" }));
    expect(onOpenSchematic).toHaveBeenCalledWith("p_no_overflow");
  });

  it("wires Explain CEX and Visualize trace actions for failing properties", () => {
    const onExplainCex = vi.fn();
    const onOpenTrace = vi.fn();

    render(
      <ProofDossier
        prop={CEX_PROP}
        fileName="arb.sv"
        srcPath="rtl/arb.sv"
        focusLine={19}
        idle={true}
        onProveSelected={() => {}}
        onOpenTrace={onOpenTrace}
        onOpenSchematic={() => {}}
        onOpenSource={() => {}}
        onExplainCex={onExplainCex}
      />,
    );

    fireEvent.click(screen.getByRole("button", { name: "✦ Explain CEX" }));
    expect(onExplainCex).toHaveBeenCalledWith("p_grant_mutex");

    fireEvent.click(screen.getByRole("button", { name: "Visualize trace" }));
    expect(onOpenTrace).toHaveBeenCalledWith("p_grant_mutex");
  });

  it("switches Focus Modes and maps cleanly to layout presets with persistence", () => {
    const st = useWorkbenchStore.getState();
    st.setFocusMode("apps");
    expect(useWorkbenchStore.getState().focusMode).toBe("apps");
    expect(useWorkbenchStore.getState().layoutPreset).toBe("signoff");
    expect(window.localStorage.getItem("informal-focus-mode")).toBe("apps");

    st.setFocusMode("engines");
    expect(useWorkbenchStore.getState().focusMode).toBe("engines");
    expect(useWorkbenchStore.getState().layoutPreset).toBe("engines");

    st.setFocusMode("certs");
    expect(useWorkbenchStore.getState().focusMode).toBe("certs");
    expect(useWorkbenchStore.getState().layoutPreset).toBe("certs");

    st.setFocusMode("triage");
    expect(useWorkbenchStore.getState().focusMode).toBe("triage");
    expect(useWorkbenchStore.getState().layoutPreset).toBe("triage");
  });
});
