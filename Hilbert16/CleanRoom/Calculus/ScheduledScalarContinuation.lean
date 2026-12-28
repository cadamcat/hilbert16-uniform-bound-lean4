import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGatherBackground
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledScalarLater
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
/-! # The later background domains of a measured answer

A guarded request selects a new answer on all its items. When the
ordinary domains fit, the selected room contains the requested room.
The background coefficients of the selected items therefore cover
the closure of the latter room, also after a restriction of the angles.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,141–158,223–241,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (D : PreparedListAnswerData V L G)

def EntryContinuations : Prop :=
  ∀ a (part : Set (Fin v)), part.Nonempty → D.On a part → ∀ (R₀ : ListRequest m n k v b) (T : ℕ),
    ∃ (B : ℕ) (r : ℝ) (pos : 0 < r),
      ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension ((D.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldItemsCovered ((D.working a).member e) (R.member e)) →
        (∀ e ∈ part, HeldEntryPrefixes ((D.working a).member e) (R.member e)) →
        ∃ next, D.FittedLater a part R next ∧ D.FullFloor next part r pos ∧
          ((D.working next).controls.jetOrder ≤ B ∧ (D.working next).controls.taylorOrder ≤ B) ∧ D.reserve next ≤ B

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C} {growth : PacketRequest m n k b → ℝ}
  {V : ServedChart C} {Y : Fin v → FrameAtom C} {g : Fin v → PacketRequest m n k b → ℝ}
  {D : PreparedListAnswerData V Y g}

def ScheduledScalarData.ItemContinuation (P : ScheduledScalarData carrier Out growth) : Prop :=
  ∀ a R, LaterRequestExtension (P.working a) R → HeldItemsCovered (P.working a) R →
    HeldEntryPrefixes (P.working a) R →
    ∃ a', PaysFiniteRequest R (P.working a') ∧
      LaterRequestExtension (P.working a) (P.working a') ∧ (P.working a').retainedJoins = R.retainedJoins ∧
      (OrdinaryRoomFits Out ((P.working a).withRoom R.ordinary) R →
        R.ordinary.larger ⊆ (P.working a').ordinary.larger ∧
        OrdinaryRoomFits Out ((P.working a).withRoom R.ordinary) (P.working a'))

theorem ScheduledScalarData.ItemContinuation.atCap {P : ScheduledScalarData carrier Out growth}
    (service : P.ItemContinuation) (shape : ∀ R Q, R.SameGrowthShape Q → growth R = growth Q)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j) :
    (P.withAngularCap shape cap positive).ItemContinuation := by
  intro a Q later held entries
  change LaterRequestExtension ((P.working a).lowerAngles cap positive) Q at later
  obtain ⟨advance, transfer⟩ := laterAtRestrictedAngles later
  obtain ⟨x, selected, extension, joins, fit⟩ := service a _ advance
    ⟨held.labels, held.uses, held.normalizations, held.transitions, held.earlierTransitions⟩ entries
  obtain ⟨payment, compatible⟩ := transfer _ selected extension
  exact ⟨x, payment, compatible, joins, fun prior => fit prior⟩

theorem PreparedListAnswerData.EntryContinuations.scalar
    (serve : D.EntryContinuations) (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q) (e : Fin v) :
    (D.scheduledScalar shape e).ItemContinuation := by
  rintro ⟨⟨a, O⟩, on, small, large⟩ R later held entries
  have original : LaterRequestExtension ((D.working a).member e) R := laterRequest_of_smallerRoom small large later
  have hold : HeldItemsCovered ((D.working a).member e) R :=
    ⟨held.labels, held.uses, held.normalizations, held.transitions, held.earlierTransitions⟩
  let Q := ListRequest.common v R
  obtain ⟨_, _, _, select⟩ := serve a {e} ⟨e, rfl⟩ on Q (max R.jetOrder R.taylorOrder)
  obtain ⟨x, ⟨active, payment, joins, room⟩, _⟩ :=
    select Q rfl (fun _ _ => rfl) (le_max_left _ _) (le_max_right _ _)
      (by rintro _ rfl; exact original) (by rintro _ rfl; exact hold) (by rintro _ rfl; exact entries)
  obtain ⟨paid, extension⟩ := payment e rfl
  have before := (refines_iff.mp later.1).1
  have after := (refines_iff.mp paid.refines).1
  refine ⟨⟨⟨x, (D.working x).controls.ordinary⟩, active, subset_rfl, subset_rfl⟩, paid,
    laterRequest_to_smallerRoom extension (after.smaller.trans before.smaller) (after.larger.trans before.larger),
    joins, fun fit => ?_⟩
  obtain ⟨wide, agrees⟩ := room (by rintro _ rfl; exact fit)
  exact ⟨wide, agrees e rfl⟩

namespace ScheduledScalarData.ItemContinuation

variable {P : ScheduledScalarData carrier Out growth}

theorem guarded (service : P.ItemContinuation) : P.GuardedLater := by
  intro a Q later held
  obtain ⟨x, paid, advance, joins, keep⟩ := service a Q later held.items held.entries
  exact ⟨x, paid, advance, joins, fun fit _ => keep fit⟩

theorem backgroundLater (service : P.ItemContinuation) (a : P.Answer) (Q : PacketRequest m n k b)
    (later : LaterRequestExtension (P.working a) Q) (held : HeldDemandsKept (P.working a) Q)
    (fit : OrdinaryRoomFits Out ((P.working a).withRoom Q.ordinary) Q) :
    BackgroundRoomFits Out ((P.working a).withRoom Q.ordinary) Q := by
  obtain ⟨x, paid, _, _, keep⟩ := service a Q later held.items held.entries
  have items := (refines_iff.mp paid.refines).2
  have all : BackgroundRoomFits Out (PacketRequest.empty Q.ordinary) Q :=
    BackgroundRoomFits.demands (P.background x) (closure_mono (keep fit).1) items.uses items.transitions
  exact BackgroundRoomFits.over all
    ⟨Finset.empty_subset _, Finset.empty_subset _, fun _ h => (List.not_mem_nil h).elim,
      fun _ h => (List.not_mem_nil h).elim, Finset.empty_subset _, fun _ h => (List.not_mem_nil h).elim⟩
    Subset.rfl

end ScheduledScalarData.ItemContinuation

#print axioms ScheduledScalarData.ItemContinuation.atCap
#print axioms PreparedListAnswerData.EntryContinuations.scalar
#print axioms ScheduledScalarData.ItemContinuation.guarded
#print axioms ScheduledScalarData.ItemContinuation.backgroundLater

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
