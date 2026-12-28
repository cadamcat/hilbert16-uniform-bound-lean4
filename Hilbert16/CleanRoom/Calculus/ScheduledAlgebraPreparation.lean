import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.ScheduledAlgebraChart
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticGather
import Hilbert16.CleanRoom.Calculus.ScheduledFixedItems
import Hilbert16.CleanRoom.Calculus.ScheduledGatherHeld
import Hilbert16.CleanRoom.Calculus.ScheduledOperandItems
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.Tools.JointLawCoordinateRule
import Hilbert16.CleanRoom.Tools.JointLawGrowthMonomial
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawMonomialRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.ExponentialMonomial.DisplayedHistoryHeldCuts
import Hilbert16.ExponentialMonomial.Pending.MonomialForwardFamilies.SourceLabelsMergeSubset
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
/-! # Held requests of the elementary formula operations

At a coordinate or polynomial, first restore the demands of the
source plan on the caller's ordinary room. The preceding closed
request already covers its own plan. A displayed monomial keeps the
output transitions and takes the factor uses from the prepared input.
Source: `03-separation.tex:91–112,132–147,191–205`,
`04-calculus.tex:141–158,245–354,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages
open Hilbert16.ExponentialMonomial Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open PositiveAnalytic ReserveDraft
open private scaleCoeffs scaleReps from Hilbert16.CleanRoom.Tools.JointLawMonomialRule

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R Q O : PacketRequest m n k b}
  {Y : Fin v → FrameAtom C} {P : FrameAtom C}

theorem held_with_items (joins : R.retainedJoins = O.retainedJoins)
    (held : HeldDemandsKept R Q) : HeldDemandsKept (O.withItems R) Q := by
  have prior (j : Fin m) (hj : j ∈ O.retainedJoins) : j ∈ R.retainedJoins := joins.symm ▸ hj
  exact ⟨fun some => held.words (joins.symm ▸ some), ⟨fun j hj => held.items.labels j (prior j hj),
      fun j hj => held.items.uses j (prior j hj), fun j hj => held.items.normalizations j (prior j hj),
      fun j hj => held.items.transitions j (prior j hj), fun j hj => held.items.earlierTransitions j (prior j hj)⟩,
    fun j hj => held.entries j (prior j hj)⟩

theorem sourceNext_held (preserves : SourcePlanPreserves C)
    (closed : ClosedDemands C R) (held : HeldDemandsKept R Q) :
    HeldDemandsKept R (sourceNext C Q) := by
  obtain ⟨items, entries⟩ := preserves R Q held.items held.entries
  have covers : (sourceNext C R).Refines R :=
    ⟨closed.labels, subset_rfl, subset_rfl, closed.uses, le_rfl, fun _ => le_rfl,
      fun _ h => h, subset_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩
  exact ⟨held.words, items.ofEarlier covers rfl, entries.ofEarlier covers rfl⟩

theorem coordinate_heldInputs (P : RealPacketField Tag F n b) (j : Fin n)
    (preserves : SourcePlanPreserves (coordinateCore P j)) (paid : (coordinateOperandMap P j).PreparedItems) :
    (coordinateOperandMap P j).HeldInputs := by
  intro O R Q closed _ held
  have step := sourceNext_held preserves closed.1 (held_at_items closed.2.1 held)
  have earlier := held_with_items closed.2.1 step
  exact paid.held (PreparationReadsWords.of_controlsSame (coordinateMap P j).controlsSame)
    O R _ closed.2.1 closed.2.2 earlier

/-- The later merge can repeat uses of a factor, but its source
only reads labels and uses already in the prepared later input. -/
theorem mergeHeld (kept : HeldDemandsKept R Q) {W : PacketRequest m n k b}
    (labels : W.labels ⊆ Q.labels) (uses : ∀ u ∈ W.domainUses, u ∈ Q.domainUses)
    (words : W.derivatives = Q.derivatives) (norms : W.normalizations = Q.normalizations)
    (steps : W.transitions = Q.transitions) :
    HeldDemandsKept R W := by
  refine ⟨?_, ⟨fun j hj l mem => kept.items.labels j hj l (labels mem),
    fun j hj u mem => kept.items.uses j hj u (uses u mem), ?_, ?_, ?_⟩, ?_⟩
  · intro nonempty
    rw [words]
    exact kept.words nonempty
  · rw [norms]
    exact kept.items.normalizations
  · rw [steps]
    exact kept.items.transitions
  · rw [steps]
    exact kept.items.earlierTransitions
  · intro j hj
    obtain ⟨ls, us, ts⟩ := kept.entries j hj
    refine ⟨fun x mem => ls x (labels mem), fun u mem => us u (uses u mem), ?_⟩
    rw [steps]
    exact ts

theorem monomial_heldInputs (P : FrameAtom C) (γ : Space m)
    (paid : (monomialOperandMap P γ).PreparedItems) : (monomialOperandMap P γ).HeldInputs := by
  intro O R Q closed _ held
  have prepared := paid.held (PreparationReadsWords.of_controlsSame (monomialMap P γ).controlsSame)
    O R Q closed.2.1 closed.2.2 held
  exact mergeHeld prepared
    (displayedSourceLabels_merge_subset F P.core γ (scaleCoeffs P) (scaleReps P) Q Q)
    (displayedSourceUses_merge_subset F P.core γ (scaleCoeffs P) (scaleReps P) Q Q) rfl rfl rfl

#print axioms sourceNext_held
#print axioms coordinate_heldInputs
#print axioms mergeHeld
#print axioms monomial_heldInputs

end Hilbert16.CleanRoom.JointGrowth
