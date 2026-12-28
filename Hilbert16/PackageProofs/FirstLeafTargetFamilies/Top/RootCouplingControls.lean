import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootFamilyCoupling
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootFamilyUniform
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.RootRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedMembers
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalPreparedRoot
import Hilbert16.RootTargets.RootControl
import Hilbert16.RootTargets.RootRequest
/-!
# Recorded quantitative thresholds at the rebuilt root

The same exact member construction retains the original common threshold
alongside its history, source precision and source bounds.
Source: 03-separation.tex:91–112,1211–1238,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Recouple the root after any certified continuation of the root request.
All numerical constants are those of this same new controlled family. -/
theorem root_coupling_with_controls {D : PacketData C}
    (R₀ R : PacketRequest m n k b) (ell : Space m)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (root : (leafRootRequest F R₀ ell).Refines R)
    (exact_states : S.Exact) (no_joins : R.retainedJoins = ∅)
    (clock : ∃ t ∈ S.family.threshold.comparisons, t.1 = RateExpression.sinceAnchor)
    (M : ℝ) (offset : ∀ q,
      (S.family.test q).workingAnchor ≤ (S.family.test q).path.anchor + M) :
    ∃ (G : CoupledFamily S.family S.evaluation C.firstBand ell)
      (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G),
      (∀ q, (P.selected q).history = S.history q) ∧
      (∀ q, (P.selected q).control.far.threshold = Q.far.threshold) ∧
      (∀ q, (P.selected q).coupled.commonBound = G.commonBound ∧
        (P.selected q).coupled.sourcePrecision = G.sourcePrecision ∧
        (P.selected q).coupled.sourceCount = G.sourceCount) ∧
      (∀ q sign i, G.sourcePrecision ≤
        (((P.selected q).coupled.packet () sign).source i).precision ∧
        (((P.selected q).coupled.packet () sign).source i).prefactor ≤ G.commonBound ∧
        G.sourcePrecision ≤ (((P.selected q).coupled.packet () sign).source i).costLower) := by
  classical
  rcases root with ⟨hlabels, _, hderivs, _, hweight, _, _, _, hjet, _, _, _, _, _⟩
  have hlabel : ∀ sign, (sign, PacketLabel.root m) ∈ R.labels := fun sign =>
    hlabels (Finset.mem_union_right _ (Hilbert16.RootTargets.rootLabels_mem m sign))
  have hzero : [] ∈ R.derivatives := hderivs (Finset.mem_union_right _
    (Hilbert16.RootTargets.rootDerivativeWords_zeroth (n + k)))
  have hfirst : ∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R.derivatives := fun slot =>
    hderivs (Finset.mem_union_right _ (Hilbert16.RootTargets.rootDerivativeWords_first (n + k) slot))
  have hleading : Hilbert16.RootTargets.leadingSideWeight F ≤ R.minimumSideWeight :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hweight)
  have hell : 2 + ∑ j, |ell j| ≤ R.minimumSideWeight :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hweight)
  obtain ⟨B, ⟨U⟩⟩ := first_band_uniform S hlabel hzero hfirst hleading
    ((le_max_right _ _).trans hjet) clock ⟨M, offset⟩
  obtain ⟨G, _, ⟨Q⟩⟩ := root_family_coupling S B U hell
  obtain ⟨P, common⟩ := selected_coupled_family S exact_states G Q (by
    intro j hj
    rw [no_joins] at hj
    simp at hj)
  refine ⟨G, Q, P, fun q => (common q).1, fun q => (common q).2.1, ?_, ?_⟩
  · intro q
    exact ⟨(common q).2.2.2.2.2.2.2.2.2.1,
      (common q).2.2.2.2.2.2.2.2.2.2.1,
      (common q).2.2.2.2.2.2.2.2.2.2.2.1⟩
  · intro q sign i
    exact ⟨(common q).2.2.2.2.1 sign i, (common q).2.2.2.2.2.1 sign i,
      (common q).2.2.2.2.2.2.1 sign i⟩


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
