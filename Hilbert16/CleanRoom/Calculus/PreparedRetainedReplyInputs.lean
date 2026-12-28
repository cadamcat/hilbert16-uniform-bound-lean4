import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.PreparedReplyClassRooms
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetAngularEstimates
import Hilbert16.CleanRoom.Calculus.WorkingRequests
import Hilbert16.CleanRoom.Tools.JointLawAskedFromReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Prepared angular requests at the retained angles -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {S : RoomComplexPathSupply C D}

/-- Preparation chooses its working room and key before the angular controls.
At retained joins the actual working request uses the prescribed angle.
Source: `03-separation.tex:91–147`. -/
def PreparedRetainedReplyInputsWith (D : PacketData C) (S : RoomComplexPathSupply C D)
    {Key : Type} (region : Key → Set (ComplexSpace n)) (fits : Key → PacketRequest m n k b → PacketRequest m n k b → Prop) : Prop :=
  ∀ request : PacketRequest m n k b, OrdinaryRequirementsAtGerm request → GapTransitionsAtBands request →
    ∀ asked : Finset (List (ComplexDerivativeSlot (n + k))), ∀ (J : ℕ)
      (E : List (PacketRequest m n k b)) (room : Set (ComplexSpace n)),
    IsOpen room → complexify b ∈ room → ∃ J' : ℕ, J ≤ J' ∧
    ∀ words : PacketRequest m n k b, KeepsLabels request words → words.derivatives ⊆ asked →
      J' ≤ words.jetOrder → J' ≤ words.taylorOrder →
    ∃ (key : Key) (bound : ℕ), IsOpen (region key) ∧ complexify b ∈ region key ∧ ∀ lower : ℝ,
      ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ request' : PacketRequest m n k b, words.SameBeforeCeiling request' →
        (∀ j ∈ request'.retainedJoins, request'.maximumJoinEpsilon j ≤ ceiling j) →
        ∀ (cut : CleanupTruncations C request') (angle gapBudget η : ℝ), 0 < angle → 0 < gapBudget → 0 < η →
          (∀ t ht hzero, ∀ a ∈ (cut t ht hzero).terms, a < max 0 t.budget + 1) →
          ∃ demand Q : PacketRequest m n k b, fits key Q (D.plan Q).working ∧
            ReplyInputsAt D S request' cut E room bound lower angle gapBudget η demand Q ∧
            ∀ j ∈ request'.retainedJoins, (D.plan Q).working.maximumJoinEpsilon j = request'.maximumJoinEpsilon j


/-- Keep the common open room of the working replies. -/
def PreparedRetainedReplyInputsByClass (D : PacketData C) (S : RoomComplexPathSupply C D) : Prop :=
  PreparedRetainedReplyInputsWith D S id (fun room _ W => room ⊆ W.ordinary.larger)

/-- Keep a representative of the actual working request class, independently of
the later angles, side weights and backstep. -/
def PreparedRetainedReplyInputsInClasses (D : PacketData C) (S : RoomComplexPathSupply C D) : Prop :=
  PreparedRetainedReplyInputsWith D S (fun (W : PacketRequest m n k b) => W.ordinary.larger)
    (fun key _ W => key.SameBeforeCeiling W)

/-- An equation class can reserve a common admission distance before
choosing the actual prepared requests of the class. -/
def PreparedRetainedReplyInputsInReservedClasses (D : PacketData C) (S : RoomComplexPathSupply C D) : Prop :=
  PreparedRetainedReplyInputsWith D S (fun (key : PacketRequest m n k b × ℝ) => key.1.ordinary.larger)
    (fun key Q W => key.1.SameBeforeCeiling W ∧ D.familyReserve Q ≤ max key.2 0)

/-- An actual bound on the datum's reserves can be attached to its
existing working-class choices. -/
theorem PreparedRetainedReplyInputsInClasses.withReserveBound
    (prepared : PreparedRetainedReplyInputsInClasses D S) (cap : ℝ)
    (bound : ∀ Q, D.familyReserve Q ≤ max cap 0) : PreparedRetainedReplyInputsInReservedClasses D S := by
  intro request germ gaps asked J E room opened contains
  obtain ⟨J', enough, chooseClass⟩ := prepared request germ gaps asked J E room opened contains
  refine ⟨J', enough, fun words keeps uses jet taylor => ?_⟩
  obtain ⟨W, limit, openedW, containsW, atLower⟩ := chooseClass words keeps uses jet taylor
  refine ⟨(W, cap), limit, openedW, containsW, fun lower => ?_⟩
  obtain ⟨ceiling, positive, inputs⟩ := atLower lower
  refine ⟨ceiling, positive, fun R before small cut angle gap η hangle hgap heta terms => ?_⟩
  obtain ⟨demand, Q, same, paid, held⟩ := inputs R before small cut angle gap η hangle hgap heta terms
  exact ⟨demand, Q, ⟨same, bound Q⟩, paid, held⟩

/-- The selected working class also has its original room receipt. -/
theorem PreparedRetainedReplyInputsInReservedClasses.toClasses
    (prepared : PreparedRetainedReplyInputsInReservedClasses D S) : PreparedRetainedReplyInputsInClasses D S := by
  intro request germ gaps asked J E room opened contains
  obtain ⟨J', enough, chooseClass⟩ := prepared request germ gaps asked J E room opened contains
  refine ⟨J', enough, fun words keeps uses jet taylor => ?_⟩
  obtain ⟨key, limit, openedW, containsW, atLower⟩ := chooseClass words keeps uses jet taylor
  refine ⟨key.1, limit, openedW, containsW, fun lower => ?_⟩
  obtain ⟨ceiling, positive, inputs⟩ := atLower lower
  refine ⟨ceiling, positive, fun R before small cut angle gap η hangle hgap heta terms => ?_⟩
  obtain ⟨demand, Q, same, paid, held⟩ := inputs R before small cut angle gap η hangle hgap heta terms
  exact ⟨demand, Q, same.1, paid, held⟩

theorem PreparedRetainedReplyInputsInClasses.toRoom (prepared : PreparedRetainedReplyInputsInClasses D S) :
    PreparedRetainedReplyInputsByClass D S := by
  intro request germ gaps asked J E room opened contains
  obtain ⟨J', le, h⟩ := prepared request germ gaps asked J E room opened contains
  refine ⟨J', le, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨W, bound, openedW, containsW, atLower⟩ := h words keeps inside jet taylor
  refine ⟨W.ordinary.larger, bound, openedW, containsW, fun lower => ?_⟩
  obtain ⟨ceiling, positive, inputs⟩ := atLower lower
  refine ⟨ceiling, positive, fun R before small cut angle gap η hangle hgap heta terms => ?_⟩
  obtain ⟨demand, Q, same, paid, exactAngles⟩ := inputs R before small cut angle gap η hangle hgap heta terms
  refine ⟨demand, Q, ?_, paid, exactAngles⟩
  change W.ordinary.larger ⊆ (D.plan Q).working.ordinary.larger
  rw [same.ordinary]


theorem PreparedRetainedReplyInputsByClass.toByClass (prepared : PreparedRetainedReplyInputsByClass D S) :
    PreparedReplyInputsByClass D S := by
  intro request germ gaps asked J E room opened contains
  obtain ⟨J', le, h⟩ := prepared request germ gaps asked J E room opened contains
  refine ⟨J', le, fun words keeps inside jet taylor => ?_⟩
  obtain ⟨room', bound, openRoom, germRoom, atLower⟩ := h words keeps inside jet taylor
  refine ⟨room', bound, openRoom, germRoom, fun lower => ?_⟩
  obtain ⟨ceiling, positive, inputs⟩ := atLower lower
  refine ⟨ceiling, positive, fun R before small cut angle gap η hangle hgap heta terms => ?_⟩
  obtain ⟨demand, Q, roomQ, paid, _⟩ := inputs R before small cut angle gap η hangle hgap heta terms
  exact ⟨demand, Q, roomQ, paid⟩

#print axioms PreparedRetainedReplyInputsInClasses.withReserveBound
#print axioms PreparedRetainedReplyInputsInReservedClasses.toClasses
#print axioms PreparedRetainedReplyInputsInClasses.toRoom
#print axioms PreparedRetainedReplyInputsByClass.toByClass

end Hilbert16.CleanRoom
