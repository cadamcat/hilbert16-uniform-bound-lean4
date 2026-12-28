import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.CouplingMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactMemberEstimates
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalFamilyIsolation
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalNormalizedCollar
import Hilbert16.PackageProofs.TerminalIsolation.Normalization
/-!
# Common terminal estimates on prescribed exact histories

The actual state equation and canonical coupling identity transport the
same formula evaluations, threshold and constants to each selected prefix.
Source: 03-separation.tex:1065–1166,1226–1238,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {R : PacketRequest m n k b}
  {p : Fin m} {ell : Space m}

/-- Transfer terminal evaluations and both estimates without choosing
new histories, finite data, thresholds or constants. -/
theorem leaf_exact_terminal_estimates
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (exact : S.Exact) (G : CoupledFamily S.family S.evaluation p ell)
    (lf : Fin k) (a : ℝ) (H : RateThreshold m) (offset constant precision collarBound : ℝ)
    (evaluation : ∀ q sign, FormulaEvaluation (S.evaluation q) (childIsolationFormula C sign p ell a)
      ((S.family.test q).admittedRegion G.bounds.threshold sign p .collar))
    (ready : ∀ q u, (S.family.test q).workingAnchor + offset ≤ u → (S.family.test q).InWindow H u)
    (scalar : ∀ q sign z, z ∈ ((S.family.test q).admittedRegion G.bounds.threshold sign p .collar) →
      (evaluation q sign).jet [] z =
        Complex.exp ((a : ℂ) * ((S.family.test q).geometry.determination sign p).scale p z) *
          ((S.evaluation q).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
        ((S.evaluation q).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z)
    (estimate : ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
      (S.family.test q).InWindow H z.re → ∀ word ∈ R.derivatives,
        ‖(evaluation q sign).jet word z‖ ≤
          constant * Real.exp (-precision * (S.family.test q).path.joinCost p z.re))
    (collar : ∀ q sign z, z ∈ ((S.family.test q).geometry.room sign p).collar →
      (S.family.test q).InWindow H z.re →
      ‖(G.packet q sign).value z * terminalNormalizer (S.family.test q).path lf a z‖ ≤ collarBound)
    (q : ℕ) (M : SelectedCoupledPrefix D.pathSupply p ell)
    (history : M.history = S.history q) (coupling : HEq M.coupled (coupledMember G q)) :
    ∃ ev : ∀ sign, FormulaEvaluation (M.evaluation ()) (childIsolationFormula C sign p ell a)
        (M.test.admittedRegion M.coupled.bounds.threshold sign p .collar),
      (∀ u, (S.family.test q).workingAnchor + offset ≤ u → M.test.InWindow H u) ∧
      (∀ sign z, z ∈ (M.test.admittedRegion M.coupled.bounds.threshold sign p .collar) →
        (ev sign).jet [] z =
          Complex.exp ((a : ℂ) * (M.test.geometry.determination sign p).scale p z) *
            ((M.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
          ((M.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z) ∧
      (∀ sign z, z ∈ (M.test.geometry.room sign p).collar →
        M.test.InWindow H z.re → ∀ word ∈ M.request.derivatives,
          ‖(ev sign).jet word z‖ ≤ constant * Real.exp (-precision * M.test.path.joinCost p z.re)) ∧
      ∀ sign z, z ∈ (M.test.geometry.room sign p).collar → M.test.InWindow H z.re →
        ‖(M.coupled.packet () sign).value z * terminalNormalizer M.test.path lf a z‖ ≤ collarBound := by
  obtain ⟨B, hB⟩ := exact q
  let state : PacketPathState C := {
    request := R
    family := S.family.reindex (fun _ : Unit => q)
    evaluation := fun _ => S.evaluation q
    bounds := B }
  have hstate : D.pathSupply.state M.history = state :=
    (congrArg D.pathSupply.state history).trans hB
  have core : ∀ st : PacketPathState C, st = state →
      ∀ cp : CoupledFamily st.family st.evaluation p ell, HEq cp (coupledMember G q) →
        ∃ ev : ∀ sign, FormulaEvaluation (st.evaluation ()) (childIsolationFormula C sign p ell a)
        ((st.family.test ()).admittedRegion cp.bounds.threshold sign p .collar),
      (∀ u, (S.family.test q).workingAnchor + offset ≤ u → (st.family.test ()).InWindow H u) ∧
      (∀ sign z, z ∈ ((st.family.test ()).admittedRegion cp.bounds.threshold sign p .collar) →
        (ev sign).jet [] z =
          Complex.exp ((a : ℂ) * ((st.family.test ()).geometry.determination sign p).scale p z) *
            ((st.evaluation ()).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z -
          ((st.evaluation ()).raw sign (PacketLabel.child p (prefixCoefficients ell p) a)).jet [] z) ∧
      (∀ sign z, z ∈ ((st.family.test ()).geometry.room sign p).collar →
        (st.family.test ()).InWindow H z.re → ∀ word ∈ st.request.derivatives,
          ‖(ev sign).jet word z‖ ≤ constant * Real.exp (-precision * (st.family.test ()).path.joinCost p z.re)) ∧
      ∀ sign z, z ∈ ((st.family.test ()).geometry.room sign p).collar → (st.family.test ()).InWindow H z.re →
        ‖(cp.packet () sign).value z * terminalNormalizer (st.family.test ()).path lf a z‖ ≤ collarBound := by
    intro st hst
    subst st
    intro cp hcp
    have hc : cp = coupledMember G q := eq_of_heq hcp
    subst cp
    exact ⟨evaluation q, ready q, scalar q, estimate q, collar q⟩
  exact core (D.pathSupply.state M.history) hstate M.coupled coupling

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
