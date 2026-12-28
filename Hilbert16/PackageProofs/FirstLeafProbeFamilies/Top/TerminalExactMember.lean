import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.Terminal
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.TerminalIsolation.CollarInterior
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Geometry
import Hilbert16.PackageProofs.TerminalIsolation.Narrowing.Rooms
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
/-!
# Exact terminal members with their supported sources

The exact state equation transports the canonical member restriction of
the common terminal coupling. Its full packet and normalized source data,
isolation estimates and domain bound survive on the recorded history.
Source: 03-separation.tex:78–112,1065–1166,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Canonical restriction keeps the whole coupling and normalized sources,
with the supplied common constants and left edges. -/
theorem probe_terminal_exact_member
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (joins : ∀ j ∈ R.retainedJoins, j < p)
    (a : ℝ) (last : p.val + 1 = m) (lf : Fin k)
    (far : CoupledFarThreshold G) (K c : ℝ) (left : ℕ → ℝ)
    (common : ∀ q, (S.family.test q).geometry.commonStart < left q)
    (start : ∀ q, (S.family.test q).workingAnchor - R.backstep ≤ left q)
    (ready : ∀ q u, left q ≤ u → far.threshold.Ready (S.family.test q).path u)
    (evaluation : ∀ q sign, FormulaEvaluation (S.evaluation q) (childIsolationFormula C sign p ell a)
      ((S.family.test q).admittedRegion G.bounds.threshold sign p .collar))
    (isolation : ∀ q sign word, word ∈ R.derivatives → ∀ z,
      z ∈ ((S.family.test q).geometry.room sign p).collar → left q < z.re →
      ‖(evaluation q sign).jet word z‖ ≤ K * Real.exp (-c * (S.family.test q).path.joinCost p z.re))
    (bounded : ∀ q sign z,
      z ∈ terminalCoupledDomain (terminalNarrowing (S.family.test q).geometry p last).geometry sign p →
      left q < z.re → ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ K)
    (source : ∀ q sign j, PacketSource (S.evaluation q) sign ((G.packet q sign).sourceBand j) far.threshold)
    (source_value : ∀ q sign j z, (source q sign j).value z =
      ((G.packet q sign).source j).value z * terminalNormalizer (S.family.test q).path lf a z)
    (source_mechanism : ∀ q sign j, (source q sign j).mechanism = ((G.packet q sign).source j).mechanism)
    (source_cost : ∀ q sign j, (source q sign j).cost = ((G.packet q sign).source j).cost)
    (source_precision : ∀ q sign j, c ≤ (source q sign j).precision)
    (source_prefactor : ∀ q sign j, (source q sign j).prefactor ≤ K)
    (defect : ∀ q sign z, z ∈ coupledDomain (S.family.test q).geometry sign p → left q < z.re →
      fderiv ℝ (fun w => (G.packet q sign).value w * terminalNormalizer (S.family.test q).path lf a w)
        z Complex.I - Complex.I *
          fderiv ℝ (fun w => (G.packet q sign).value w * terminalNormalizer (S.family.test q).path lf a w) z 1 =
            ∑ j, (source q sign j).value z) :
    ∀ q, ∃ (next : SelectedCoupledPrefix D.pathSupply p ell)
      (far' : CoupledFarThreshold next.coupled)
      (evaluation' : ∀ sign, FormulaEvaluation (next.evaluation ()) (childIsolationFormula C sign p ell a)
        {z ∈ ((terminalNarrowing next.test.geometry p last).geometry.room sign p).collar | left q < z.re})
      (source' : ∀ sign j, PacketSource (next.evaluation ()) sign
        ((next.coupled.packet () sign).sourceBand j) far'.threshold),
      next.history = S.history q ∧ next.request = R ∧ HEq next.test (S.family.test q) ∧
      (next.evaluation ()).lift = (S.evaluation q).lift ∧ HEq next.coupled (probeCoupledMember G q) ∧
      HEq source' (source q) ∧ far'.threshold = far.threshold ∧
      next.test.geometry.commonStart < left q ∧
      (∀ u, left q ≤ u → far'.threshold.Ready next.test.path u) ∧
      (∀ sign, (next.coupled.packet () sign).value = (G.packet q sign).value) ∧
      (∀ sign z, z ∈ terminalCoupledDomain (terminalNarrowing next.test.geometry p last).geometry sign p →
        left q < z.re → ‖(next.coupled.packet () sign).value z * terminalNormalizer next.test.path lf a z‖ ≤ K) ∧
      (∀ sign word, word ∈ next.request.derivatives → ∀ z,
        z ∈ ((terminalNarrowing next.test.geometry p last).geometry.room sign p).collar → left q < z.re →
        ‖(evaluation' sign).jet word z‖ ≤ K * Real.exp (-c * next.test.path.joinCost p z.re)) ∧
      (∀ sign j z, (source' sign j).value z =
        ((next.coupled.packet () sign).source j).value z * terminalNormalizer next.test.path lf a z) ∧
      (∀ sign j, (source' sign j).mechanism = ((next.coupled.packet () sign).source j).mechanism) ∧
      (∀ sign j, (source' sign j).cost = ((next.coupled.packet () sign).source j).cost) ∧
      (∀ sign j, c ≤ (source' sign j).precision) ∧
      (∀ sign j, (source' sign j).prefactor ≤ K) ∧
      ∀ sign z, z ∈ coupledDomain next.test.geometry sign p → left q < z.re →
        fderiv ℝ (fun w => (next.coupled.packet () sign).value w * terminalNormalizer next.test.path lf a w)
          z Complex.I - Complex.I *
            fderiv ℝ (fun w => (next.coupled.packet () sign).value w * terminalNormalizer next.test.path lf a w) z 1 =
              ∑ j, (source' sign j).value z := by
  intro q
  obtain ⟨B, hB⟩ := exact q
  let state : PacketPathState C := {
    request := R
    family := S.family.reindex (fun _ : Unit => q)
    evaluation := fun _ => S.evaluation q
    bounds := B }
  have core : ∀ st : PacketPathState C, st = state →
      ∃ (cp : CoupledFamily st.family st.evaluation p ell) (ctl : CoupledQuantitativeControl cp)
        (far' : CoupledFarThreshold cp)
        (ev : ∀ sign, FormulaEvaluation (st.evaluation ()) (childIsolationFormula C sign p ell a)
          {z ∈ ((terminalNarrowing (st.family.test ()).geometry p last).geometry.room sign p).collar | left q < z.re})
        (src : ∀ sign j, PacketSource (st.evaluation ()) sign ((cp.packet () sign).sourceBand j) far'.threshold),
        st.request = R ∧ HEq (st.family.test ()) (S.family.test q) ∧
        (st.evaluation ()).lift = (S.evaluation q).lift ∧ HEq cp (probeCoupledMember G q) ∧
        HEq src (source q) ∧ far'.threshold = far.threshold ∧
        (st.family.test ()).geometry.commonStart < left q ∧
        (∀ u, left q ≤ u → far'.threshold.Ready (st.family.test ()).path u) ∧
        (∀ sign, (cp.packet () sign).value = (G.packet q sign).value) ∧
        (∀ sign z, z ∈ terminalCoupledDomain (terminalNarrowing (st.family.test ()).geometry p last).geometry sign p →
          left q < z.re → ‖(cp.packet () sign).value z * terminalNormalizer (st.family.test ()).path lf a z‖ ≤ K) ∧
        (∀ sign word, word ∈ st.request.derivatives → ∀ z,
          z ∈ ((terminalNarrowing (st.family.test ()).geometry p last).geometry.room sign p).collar → left q < z.re →
          ‖(ev sign).jet word z‖ ≤ K * Real.exp (-c * (st.family.test ()).path.joinCost p z.re)) ∧
        (∀ sign j z, (src sign j).value z =
          ((cp.packet () sign).source j).value z * terminalNormalizer (st.family.test ()).path lf a z) ∧
        (∀ sign j, (src sign j).mechanism = ((cp.packet () sign).source j).mechanism) ∧
        (∀ sign j, (src sign j).cost = ((cp.packet () sign).source j).cost) ∧
        (∀ sign j, c ≤ (src sign j).precision) ∧
        (∀ sign j, (src sign j).prefactor ≤ K) ∧
        (∀ sign z, z ∈ coupledDomain (st.family.test ()).geometry sign p → left q < z.re →
          fderiv ℝ (fun w => (cp.packet () sign).value w * terminalNormalizer (st.family.test ()).path lf a w)
            z Complex.I - Complex.I *
              fderiv ℝ (fun w => (cp.packet () sign).value w * terminalNormalizer (st.family.test ()).path lf a w) z 1 =
                ∑ j, (src sign j).value z) ∧
        ∀ j ∈ st.request.retainedJoins, j < p := by
    intro st hst
    subst st
    let ev : ∀ sign, FormulaEvaluation (S.evaluation q) (childIsolationFormula C sign p ell a)
        {z ∈ ((terminalNarrowing (S.family.test q).geometry p last).geometry.room sign p).collar |
          left q < z.re} := fun sign => (evaluation q sign).restrict fun z hz =>
      ⟨terminalNarrowRoom_collar_subset (S.family.test q).geometry p sign p hz.1,
        (start q).trans hz.2.le, far.packet_ready q z.re (ready q z.re hz.2.le)⟩
    refine ⟨probeCoupledMember G q, probeControlMember Q q, probeFarMember far q,
      ev, source q, rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl, rfl,
      common q, ready q, fun _ => rfl, bounded q, ?_,
      source_value q, source_mechanism q, source_cost q, source_precision q,
      source_prefactor q, defect q, joins⟩
    intro sign word hw z hz hu
    exact isolation q sign word hw z
      (terminalNarrowRoom_collar_subset (S.family.test q).geometry p sign p hz) hu
  obtain ⟨cp, ctl, far', ev, src, hreq, htest, hlift, hcp, hsrc, hfar, hcommon, hready,
      hvalue, hbound, hisolation, hsourcevalue, hmechanism, hcost, hprecision, hprefactor, hdefect, hnlj⟩ :=
    core (D.pathSupply.state (S.history q)) hB
  let next : SelectedCoupledPrefix D.pathSupply p ell := {
    history := S.history q
    coupled := cp
    control := ctl
    no_later_joins := hnlj }
  exact ⟨next, far', ev, src, rfl, hreq, htest, hlift, hcp, hsrc, hfar, hcommon,
    hready, hvalue, hbound, hisolation, hsourcevalue, hmechanism, hcost, hprecision, hprefactor, hdefect⟩

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
