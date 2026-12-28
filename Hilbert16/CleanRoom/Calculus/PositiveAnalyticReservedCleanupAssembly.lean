import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReservedProbeSelection
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.Retest.FormalArray
/-! # Angular and preparation ceilings for reserved cleanup replies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The angular estimates at a prescribed ceiling, after the
common angular demands and the reply's ordinary room are fixed.
Source: `03-separation.tex:91–147` and `04-calculus.tex:40–77,494–537`. -/
abbrev CleanupAngularRepliesAt (D : PacketData C) (S : RoomComplexPathSupply C D)
    (mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag) (nominal : PacketRequest m n k b)
    (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)) (bound : ℕ)
    (lower lead : ℝ) (ceiling : Fin m → ℝ) : Prop :=
  ∀ request : PacketRequest m n k b, nominal.withBandGapTransitions.SameBeforeCeiling request →
    (∀ j ∈ request.retainedJoins, request.maximumJoinEpsilon j ≤ ceiling j) →
    GapTransitionsAtJoins request →
    ∃ (cut : CleanupTruncations C request) (angle budget η : ℝ),
      0 < angle ∧ 0 < budget ∧ 0 < η ∧ cut = sourceCleanupCut C request ∧
      (∀ t ht hzero, ∀ a ∈ (cut t ht hzero).terms, a < max 0 t.budget + 1) ∧
      ∀ demand prepared : PacketRequest m n k b,
        ReplyInputsAt D S request cut E room bound lower angle budget η demand prepared →
        RepliesAfterUsing .bounded D S mark prepared request cut lead

/-- Preparation serves a prescribed ceiling using one representative
and one reserve bound for the actual working class.
Source: `03-separation.tex:91–147` and `04-calculus.tex:40–77,494–537`. -/
abbrev ReservedCleanupPreparationAt (D : PacketData C) (S : RoomComplexPathSupply C D)
    (nominal representative : PacketRequest m n k b) (E : List (PacketRequest m n k b))
    (room : Set (ComplexSpace n)) (bound : ℕ) (reserveBound : ℝ) (ceiling : Fin m → ℝ) : Prop :=
  ∀ (lower : ℝ) (request : PacketRequest m n k b), nominal.withBandGapTransitions.SameBeforeCeiling request →
    (∀ j ∈ request.retainedJoins, request.maximumJoinEpsilon j ≤ ceiling j) →
    ∀ (cut : CleanupTruncations C request) (angle budget η : ℝ), 0 < angle → 0 < budget → 0 < η →
      (∀ t ht hzero, ∀ a ∈ (cut t ht hzero).terms, a < max 0 t.budget + 1) →
      ∃ demand prepared : PacketRequest m n k b,
        let W := (D.plan prepared).working
        representative.SameBeforeCeiling W ∧ D.familyReserve prepared ≤ reserveBound ∧
        ReplyInputsAt D S request cut E room bound lower angle budget η demand prepared ∧
        ∀ j ∈ request.retainedJoins, W.maximumJoinEpsilon j = request.maximumJoinEpsilon j

/-- The angular and preparation receipts at one nominal request give its
canonical reserved reply class at the smaller of their ceilings. -/
theorem reservedCleanupReplyClass_of_angular_and_preparation
    {R representative : PacketRequest m n k b} {E : List (PacketRequest m n k b)}
    {room : Set (ComplexSpace n)} {bound : ℕ} {lower lead reserveBound : ℝ}
    {angularCap preparationCap : Fin m → ℝ}
    (atBound : CleanupAngularRepliesAt D S mark R E room bound lower lead angularCap)
    (inputs : ReservedCleanupPreparationAt D S R representative E room bound reserveBound preparationCap) :
    ReservedCleanupReplyClass D S mark R representative bound (fun j => min (angularCap j) (preparationCap j))
      lead reserveBound := by
  intro request same below
  have gaps := ((withBandGapTransitions_gaps R).of_transitions same.transitions).joins
  obtain ⟨cut, angle, budget, η, angle0, budget0, η0, cutEq, terms, serve⟩ :=
    atBound request same (fun j hj => (below j hj).trans (min_le_left _ _)) gaps
  obtain ⟨demand, prepared, actualClass, reserveFits, paid, held⟩ :=
    inputs lower request same (fun j hj => (below j hj).trans (min_le_right _ _)) cut angle budget η
      angle0 budget0 η0 terms
  have reply := serve demand prepared paid
  obtain ⟨_, _, working, jetFit, taylorFit, _⟩ := paid
  exact ⟨prepared, working, actualClass, jetFit, taylorFit, held, reserveFits, cutEq ▸ reply⟩

/-- At fixed items and a finite word demand, intersect the angular and
preparation ceilings. The order and reserve belong to the same working
class that serves the canonical cleanup cut.
Source: `03-separation.tex:91–147` and `04-calculus.tex:40–77,494–537,795–855`. -/
theorem reservedCleanupReplyClassesAbove_of_angular_and_preparation
    (items : PacketRequest m n k b) (asked : Finset (List (ComplexDerivativeSlot (n + k))))
    (angularOrder : ℕ) (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n))
    (lead : ℝ) (lead0 : 0 ≤ lead) (angularCap preparationCap : Fin m → ℝ)
    (angularPositive : ∀ j, 0 < angularCap j) (preparationPositive : ∀ j, 0 < preparationCap j)
    (angular : ∀ R : PacketRequest m n k b, KeepsLabels items.withBandGapTransitions R.withBandGapTransitions →
      R.derivatives ⊆ asked → angularOrder ≤ R.jetOrder → angularOrder ≤ R.taylorOrder →
      ∃ lower : ℝ, ∀ bound : ℕ, CleanupAngularRepliesAt D S mark R E room bound lower lead angularCap)
    (prepare : ∃ minimum : ℕ, angularOrder ≤ minimum ∧
      ∀ R : PacketRequest m n k b, KeepsLabels items.withBandGapTransitions R.withBandGapTransitions →
        R.derivatives ⊆ asked → minimum ≤ R.jetOrder → minimum ≤ R.taylorOrder →
        ∃ (representative : PacketRequest m n k b) (bound : ℕ) (reserveBound : ℝ),
          IsOpen representative.ordinary.larger ∧ Blueprint.complexify b ∈ representative.ordinary.larger ∧
          0 ≤ reserveBound ∧ ReservedCleanupPreparationAt D S R representative E room bound reserveBound preparationCap) :
    ReservedCleanupReplyClassesAbove D S mark items asked (fun j => min (angularCap j) (preparationCap j)) := by
  obtain ⟨minimum, enough, atWords⟩ := prepare
  refine ⟨minimum, lead, lead0, fun R keeps words jets taylor => ?_⟩
  obtain ⟨lower, atBound⟩ := angular R keeps words (enough.trans jets) (enough.trans taylor)
  obtain ⟨representative, bound, reserveBound, opened, center, reserve0, inputs⟩ := atWords R keeps words jets taylor
  refine ⟨representative, bound, fun j => min (angularCap j) (preparationCap j), reserveBound, opened, center,
    fun j => lt_min (angularPositive j) (preparationPositive j), fun _ _ => le_rfl, reserve0, ?_⟩
  exact reservedCleanupReplyClass_of_angular_and_preparation (atBound bound) inputs

#print axioms reservedCleanupReplyClass_of_angular_and_preparation
#print axioms reservedCleanupReplyClassesAbove_of_angular_and_preparation

end Hilbert16.CleanRoom.PositiveAnalytic
