import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildItems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.GeneralFamilyFromJoins
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalRequest
import Hilbert16.RootTargets.RootRequest
/-!
# Finite controls retained by the terminal demand

The terminal demand adds its coefficient labels and transition windows,
while retaining all selected prefix labels, joins and normalization lists.
Source: 03-separation.tex:91–112,1118–1166,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Every finite input for recoupling at the same level survives the
terminal continuation, with the requested side-weight and window slack. -/
theorem leaf_terminal_coupling_request_controls
    {R R' : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
    {G : CoupledFamily A E p ell} (Q : CoupledQuantitativeControl G) (a : ℝ)
    (href : (leafTerminalRequest C R p ell a R.ordinary).Refines R')
    (newjoins : R'.retainedJoins = R.retainedJoins)
    (oldjoins : ∀ j ∈ R.retainedJoins, j < p) (window : 2 ≤ R'.collarWindowConstant) :
    (∀ sign j, j ≤ p → (sign, ⟨j.castSucc, prefixCoefficients ell j⟩) ∈ R'.labels) ∧
    (∀ j, j < p → j ∈ R'.retainedJoins) ∧
    (∀ j ∈ R'.retainedJoins, j < p) ∧
    (∀ j : Fin m, j ≤ p → ∃ rs : List (NormalizationRequest m),
      (∀ r ∈ rs, r ∈ R'.normalizations ∧ r.band = j) ∧
      ∀ l, (rs.map (fun r => r.exponent l)).sum = if j ≤ l ∧ l < p then ell l else 0) ∧
    [] ∈ R'.derivatives ∧
    (∀ slot : ComplexDerivativeSlot (n + k), [slot] ∈ R'.derivatives) ∧
    Hilbert16.RootTargets.leadingSideWeight F ≤ R'.minimumSideWeight ∧
    (2 + ∑ j, |ell j| ≤ R'.minimumSideWeight) ∧
    2 ≤ R'.taylorOrder ∧ 2 ≤ R'.collarWindowConstant := by
  classical
  refine ⟨fun sign j hj => href.1 (Finset.mem_union_left _ (Q.raw_labels sign j hj)),
    ?_, ?_, ?_, href.2.2.1 Q.zeroth, fun slot => href.2.2.1 (Q.first slot), ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [newjoins]
    exact Q.retained_joins j hj
  · intro j hj
    rw [newjoins] at hj
    exact oldjoins j hj
  · intro j hj
    obtain ⟨rs, hmem, hsum⟩ := Q.normalizations j hj
    exact ⟨rs, fun r hr => ⟨href.2.2.2.2.2.2.2.1 (hmem r hr).1, (hmem r hr).2⟩, hsum⟩
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans href.2.2.2.2.1)
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans href.2.2.2.2.1)
  · exact (le_max_right _ _).trans href.2.2.2.2.2.2.2.2.2.1
  · exact window

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
