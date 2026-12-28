import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.GeneralFamilyFromJoins
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalJoinTransport
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.TerminalRequest
import Hilbert16.PackageProofs.TerminalIsolation.SeamOverlap
import Hilbert16.RootTargets.RootRequest
/-!
# Full coupling on the common terminal successor

All original joins and normalizations remain at the same level. Their
common inherited error constructs the terminal packets, quantitative
controls and selected prefixes on the prescribed successor pieces.
Source: 03-separation.tex:270–294,1118–1166,1335–1392.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The same terminal pieces are retained by the complete controlled
coupling, with one far threshold and exact selected histories. -/
theorem probe_terminal_control
    {R R' : PacketRequest m n k b} {p : Fin m} {ell : Space m}
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (S' : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R')
    {G : CoupledFamily S.family S.evaluation p ell} (Q : CoupledQuantitativeControl G)
    (exact : S'.Exact) (floor : S'.StartFloor)
    (href : (probeTerminalRequest C ell R p (ell p)).Refines R')
    (extension : LaterRequestExtension R R')
    (joins : ∀ j ∈ R.retainedJoins, j < p)
    (newjoins : R'.retainedJoins = R.retainedJoins)
    (window : 2 ≤ R'.collarWindowConstant)
    (shift : ℝ) (nonnegative : 0 ≤ shift) (successor : S.Successor shift S')
    (kept : ExpressionsKept S.family S'.family)
    (phase : UniformHorizontalPhase S'.family)
    (clock : ∃ t ∈ S'.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (offset : ℝ) (anchor : ∀ q,
      (S'.family.test q).workingAnchor ≤ (S'.family.test q).path.anchor + offset)
    (piece : ∀ q sign (j : Fin m), j ≤ p → FormulaEvaluation (S'.evaluation q)
      (coupledFormula sign j p ell) (((S'.family.test q).geometry.room sign j).domain ∩
        (S'.evaluation q).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    ∃ (G' : CoupledFamily S'.family S'.evaluation p ell)
      (Q' : CoupledQuantitativeControl G') (P' : SelectedCoupledFamily D.pathSupply G'),
      G'.bounds.constant = S'.bounds.constant ∧ Q'.far.threshold = G'.bounds.threshold ∧
      (∀ q, (P'.selected q).history = S'.history q ∧
        (P'.selected q).control.far.threshold = Q'.far.threshold ∧
        (P'.selected q).coupled.bounds.threshold = G'.bounds.threshold) ∧
      Q'.cutoffLoss.value = (fun u => Real.exp (-u)) ∧
      ∀ q sign, (G'.packet q sign).piece =
        Hilbert16.PackageProofs.TerminalIsolation.rootAlignedPieces (S'.evaluation q) ell (piece q) sign := by
  rcases extension.1 with
    ⟨labels, _, derivatives, _, _, _, _, normalizations, _, _, _, _, _, _⟩
  have raw : ∀ sign j, j ≤ p →
      (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R'.labels :=
    fun sign j hj => labels (Q.raw_labels sign j hj)
  have retained : ∀ j, j < p → j ∈ R'.retainedJoins := by
    intro j hj
    rw [newjoins]
    exact Q.retained_joins j hj
  have noLater : ∀ j ∈ R'.retainedJoins, j < p := by
    intro j hj
    rw [newjoins] at hj
    exact joins j hj
  have norms : ∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R'.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0 := by
    intro j hj
    obtain ⟨rs, hmem, hsum⟩ := Q.normalizations j hj
    exact ⟨rs, fun r hr => ⟨normalizations (hmem r hr).1, (hmem r hr).2⟩, hsum⟩
  have side : Hilbert16.RootTargets.leadingSideWeight F ≤ R'.minimumSideWeight :=
    (le_max_left _ _).trans ((le_max_right _ _).trans href.2.2.2.2.1)
  have taylor : 2 ≤ R'.taylorOrder :=
    (le_max_right _ _).trans href.2.2.2.2.2.2.2.2.2.1
  have weight : 2 + ∑ j, |Function.update ell p (ell p) j| ≤ R'.minimumSideWeight :=
    (le_max_right _ _).trans ((le_max_right _ _).trans href.2.2.2.2.1)
  rw [Function.update_eq_self] at weight
  obtain ⟨H, hH, join⟩ := probe_terminal_join_transport S S' G Q shift nonnegative
    successor kept clock offset anchor raw piece
  exact probe_general_family_from_joins S' exact floor p ell piece raw retained noLater norms
    (derivatives Q.zeroth) (fun slot => derivatives (Q.first slot)) side taylor window
    phase clock offset anchor (fun q => weight.trans (S'.family.test q).side_weight_guard)
    G.commonBound G.sourcePrecision G.commonBound_positive G.sourcePrecision_positive H hH join

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
