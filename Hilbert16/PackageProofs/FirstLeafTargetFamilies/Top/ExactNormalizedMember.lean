import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactMember
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GlobalNormalizedTerminalSources
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
/-!
# Normalized sources on exact selected histories

The supported source list is restricted before terminal normalization.
Its actual products, costs and common threshold are then transported to
one-member couplings on the prescribed histories.
Source: 03-separation.tex:174–205,1118–1147,1226–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Realize a common normalized source calculation at an exact history,
keeping the prescribed source count, coefficients, costs and threshold. -/
theorem leaf_exact_normalized_member
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (Q : CoupledQuantitativeControl G) (joins : ∀ j ∈ R.retainedJoins, j < p)
    (lf : Fin k) (a : ℝ) (far : CoupledFarThreshold G)
    (source : ∀ q sign (j : Fin (G.packet q sign).sourceCount),
      PacketSource (S.evaluation q) sign ((G.packet q sign).sourceBand j) far.threshold)
    (values : ∀ q sign j z, (source q sign j).value z =
      ((G.packet q sign).source j).value z * terminalNormalizer (S.family.test q).path lf a z)
    (data : ∀ q sign j,
      (source q sign j).mechanism = ((G.packet q sign).source j).mechanism ∧
      (source q sign j).cost = ((G.packet q sign).source j).cost ∧
      (source q sign j).costLower = ((G.packet q sign).source j).costLower ∧
      (source q sign j).prefactor = ((G.packet q sign).source j).prefactor ∧
      (source q sign j).precision = ((G.packet q sign).source j).precision / 2)
    (bounds : ∀ q sign j,
      G.sourcePrecision / 2 ≤ (source q sign j).precision ∧
      G.sourcePrecision ≤ (source q sign j).costLower ∧
      (source q sign j).prefactor ≤ G.commonBound)
    (defect : ∀ q sign z, z ∈ coupledDomain (S.family.test q).geometry sign p →
      (S.family.test q).workingAnchor - R.backstep ≤ z.re →
      far.threshold.Ready (S.family.test q).path z.re →
      fderiv ℝ (fun w => (G.packet q sign).value w *
        terminalNormalizer (S.family.test q).path lf a w) z Complex.I -
        Complex.I * fderiv ℝ (fun w => (G.packet q sign).value w *
          terminalNormalizer (S.family.test q).path lf a w) z 1 =
        ∑ j, (source q sign j).value z) (q : ℕ) :
    ∃ M : SelectedCoupledPrefix D.pathSupply p ell,
      M.history = S.history q ∧ M.request = R ∧ HEq M.test (S.family.test q) ∧
      (∀ sign, (M.coupled.packet () sign).value = (G.packet q sign).value) ∧
      (M.evaluation ()).lift = (S.evaluation q).lift ∧
      HEq M.coupled (coupledMember G q) ∧ HEq M.control (controlMember Q q) ∧
      M.coupled.commonBound = G.commonBound ∧ M.coupled.sourcePrecision = G.sourcePrecision ∧
      M.coupled.sourceCount = G.sourceCount ∧
      ∃ Fr : CoupledFarThreshold M.coupled, Fr.threshold = far.threshold ∧
        ∃ src : ∀ sign (j : Fin (M.coupled.packet () sign).sourceCount),
          PacketSource (M.evaluation ()) sign ((M.coupled.packet () sign).sourceBand j) Fr.threshold,
          (∀ sign j z, (src sign j).value z =
            ((M.coupled.packet () sign).source j).value z * terminalNormalizer M.test.path lf a z) ∧
          (∀ sign j, (src sign j).mechanism = ((M.coupled.packet () sign).source j).mechanism ∧
            (src sign j).cost = ((M.coupled.packet () sign).source j).cost ∧
            (src sign j).costLower = ((M.coupled.packet () sign).source j).costLower ∧
            (src sign j).prefactor = ((M.coupled.packet () sign).source j).prefactor ∧
            (src sign j).precision = ((M.coupled.packet () sign).source j).precision / 2) ∧
          (∀ sign j, G.sourcePrecision / 2 ≤ (src sign j).precision ∧
            G.sourcePrecision ≤ (src sign j).costLower ∧ (src sign j).prefactor ≤ G.commonBound) ∧
          ∀ sign z, z ∈ coupledDomain M.test.geometry sign p →
            M.test.workingAnchor - M.request.backstep ≤ z.re → Fr.threshold.Ready M.test.path z.re →
            fderiv ℝ (fun w => (M.coupled.packet () sign).value w *
              terminalNormalizer M.test.path lf a w) z Complex.I -
              Complex.I * fderiv ℝ (fun w => (M.coupled.packet () sign).value w *
                terminalNormalizer M.test.path lf a w) z 1 = ∑ j, (src sign j).value z := by
  obtain ⟨B, hB⟩ := exact q
  let state : PacketPathState C := {
    request := R
    family := S.family.reindex (fun _ : Unit => q)
    evaluation := fun _ => S.evaluation q
    bounds := B }
  have hstate : D.pathSupply.state (S.history q) = state := hB
  have core : ∀ st : PacketPathState C, st = state →
      ∃ cp : CoupledFamily st.family st.evaluation p ell,
        ∃ ctl : CoupledQuantitativeControl cp,
          st.request = R ∧ HEq (st.family.test ()) (S.family.test q) ∧
          (∀ sign, (cp.packet () sign).value = (G.packet q sign).value) ∧
          (st.evaluation ()).lift = (S.evaluation q).lift ∧
          HEq cp (coupledMember G q) ∧ HEq ctl (controlMember Q q) ∧
          cp.commonBound = G.commonBound ∧ cp.sourcePrecision = G.sourcePrecision ∧
          cp.sourceCount = G.sourceCount ∧
          ∃ Fr : CoupledFarThreshold cp, Fr.threshold = far.threshold ∧
            ∃ src : ∀ sign (j : Fin (cp.packet () sign).sourceCount),
              PacketSource (st.evaluation ()) sign ((cp.packet () sign).sourceBand j) Fr.threshold,
              (∀ sign j z, (src sign j).value z = ((cp.packet () sign).source j).value z *
                terminalNormalizer (st.family.test ()).path lf a z) ∧
              (∀ sign j, (src sign j).mechanism = ((cp.packet () sign).source j).mechanism ∧
                (src sign j).cost = ((cp.packet () sign).source j).cost ∧
                (src sign j).costLower = ((cp.packet () sign).source j).costLower ∧
                (src sign j).prefactor = ((cp.packet () sign).source j).prefactor ∧
                (src sign j).precision = ((cp.packet () sign).source j).precision / 2) ∧
              (∀ sign j, G.sourcePrecision / 2 ≤ (src sign j).precision ∧
                G.sourcePrecision ≤ (src sign j).costLower ∧ (src sign j).prefactor ≤ G.commonBound) ∧
              ∀ sign z, z ∈ coupledDomain (st.family.test ()).geometry sign p →
                (st.family.test ()).workingAnchor - st.request.backstep ≤ z.re →
                Fr.threshold.Ready (st.family.test ()).path z.re →
                fderiv ℝ (fun w => (cp.packet () sign).value w *
                  terminalNormalizer (st.family.test ()).path lf a w) z Complex.I -
                  Complex.I * fderiv ℝ (fun w => (cp.packet () sign).value w *
                    terminalNormalizer (st.family.test ()).path lf a w) z 1 =
                  ∑ j, (src sign j).value z := by
    intro st hst
    subst st
    exact ⟨coupledMember G q, controlMember Q q, rfl, HEq.rfl, fun _ => rfl,
      rfl, HEq.rfl, HEq.rfl, rfl, rfl, rfl, farMember far q, rfl,
      source q, values q, data q, bounds q, defect q⟩
  obtain ⟨cp, ctl, request, test, value, lift, hc, hq, cb, sp, sc, normalized⟩ :=
    core (D.pathSupply.state (S.history q)) hstate
  let M : SelectedCoupledPrefix D.pathSupply p ell := {
    history := S.history q
    coupled := cp
    control := ctl
    no_later_joins := by simpa only [request] using joins }
  exact ⟨M, rfl, request, test, value, lift, hc, hq, cb, sp, sc, normalized⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
