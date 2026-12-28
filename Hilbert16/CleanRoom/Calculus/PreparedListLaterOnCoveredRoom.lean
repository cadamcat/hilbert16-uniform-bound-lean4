import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedCappedLaterClass
import Hilbert16.CleanRoom.Calculus.PreparedScalarReplyOnCoveredRoom
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
import Hilbert16.Retest.FormalArray
/-! # Selected later list answers on a covered ordinary room -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

private theorem fits_reboxed {D : PacketCore Tag F n b} {base ask : PacketRequest m n k b}
    {old new last : OrdinaryRoom n b} (same : new.larger = old.larger)
    (fits : OrdinaryRoomFits D (base.withRoom old) ask) :
    OrdinaryRoomFits D (base.withRoom new) (ask.withRoom last) := by
  refine ⟨fun sign α terminal uses => ?_, fun U listed fresh => ?_, fun U uses => ?_⟩
  · exact (closure_mono same.le).trans (fits.1 sign α terminal uses)
  · exact (closure_mono same.le).trans (fits.2.1 U listed fresh)
  · exact (closure_mono same.le).trans (fits.2.2 U uses)

/-- Intersect the ordinary room of a later request with the room of its parent. -/
def coveredLaterRequest (old : OrdinaryRoom n b) (R : ListRequest m n k v b) :
    ListRequest m n k v b :=
  ⟨R.controls.withRoom (roomInter R.controls.ordinary old), R.items⟩

/-- Read a later request on the covered room using the specified answer selector. -/
theorem selectLaterOnCoveredRoom {Answer : Type}
    (working : Answer → ListRequest m n k v b) (on : Answer → Set (Fin v) → Prop) (a : Answer) (part : Set (Fin v))
    (nonempty : part.Nonempty)
    (parent : OrdinaryRoom n b) (parentCovered : parent.larger ⊆ (working a).controls.ordinary.larger)
    (R : ListRequest m n k v b)
    (later : ∀ e ∈ part, LaterRequestExtension (((working a).member e).withRoom parent) (R.member e))
    (fits : ∀ e ∈ part, OrdinaryRoomFits (L e).core
      (((working a).member e).withRoom R.controls.ordinary) (R.member e))
    (receipt : Answer → Prop)
    (select : let Q := coveredLaterRequest (working a).controls.ordinary R
      (∀ e ∈ part, LaterRequestExtension ((working a).member e) (Q.member e)) →
      ∃ a', on a' part ∧
        (∀ e ∈ part, PaysFiniteRequest (Q.member e) ((working a').member e) ∧
          LaterRequestExtension ((working a).member e) ((working a').member e)) ∧
        (working a').controls.retainedJoins = Q.controls.retainedJoins ∧
        ((∀ e ∈ part, OrdinaryRoomFits (L e).core (((working a).member e).withRoom Q.controls.ordinary) (Q.member e)) →
          Q.controls.ordinary.larger ⊆ (working a').controls.ordinary.larger ∧
          ∀ e ∈ part, OrdinaryRoomFits (L e).core (((working a).member e).withRoom Q.controls.ordinary)
            ((working a').member e)) ∧ receipt a') :
    ∃ a', on a' part ∧ (working a').controls.ordinary.larger = R.controls.ordinary.larger ∧
      (working a').controls.retainedJoins = R.controls.retainedJoins ∧ receipt a' ∧
      ∀ e ∈ part,
        PaysFiniteRequest (R.member e) (((working a').member e).withRoom R.controls.ordinary) ∧
        LaterRequestExtension (((working a).member e).withRoom parent)
          (((working a').member e).withRoom R.controls.ordinary) ∧
        OrdinaryRoomFits (L e).core (((working a).member e).withRoom R.controls.ordinary)
          (((working a').member e).withRoom R.controls.ordinary) := by
  obtain ⟨e, he⟩ := nonempty
  have inParent : R.controls.ordinary.larger ⊆ (working a).controls.ordinary.larger :=
    ((later e he).1.2.2.2.2.2.2.2.2.2.2.2.2.1).trans parentCovered
  let room := roomInter R.controls.ordinary (working a).controls.ordinary
  let ask := coveredLaterRequest (working a).controls.ordinary R
  have same : room.larger = R.controls.ordinary.larger := inter_eq_left.mpr inParent
  have oldLater (i : Fin v) (hi : i ∈ part) :
      LaterRequestExtension ((working a).member i) (ask.member i) := by
    obtain ⟨⟨labels, joins, words, uses, side, angles, transitions, normalizations,
      jet, taylor, backstep, _, _, named⟩, controls⟩ := later i hi
    exact ⟨⟨labels, joins, words, uses, side, angles, transitions, normalizations,
      jet, taylor, backstep, inter_subset_right, inter_subset_right, named⟩, controls⟩
  obtain ⟨a', on', paid, joins, keep, keptReceipt⟩ := select oldLater
  obtain ⟨covered, fitMore⟩ := keep (fun i hi => fits_reboxed (last := room) same (fits i hi))
  have subsetAsk : (working a').controls.ordinary.larger ⊆ room.larger :=
    (paid e he).1.refines.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨a', on', subset_antisymm (subsetAsk.trans same.le) (same.ge.trans covered), joins, keptReceipt, ?_⟩
  intro i hi
  obtain ⟨pay, successor⟩ := paid i hi
  have finalPay : PaysFiniteRequest (R.member i) (((working a').member i).withRoom R.controls.ordinary) :=
    ⟨pay.refines.onOrdinaryRoom R.controls.ordinary, pay.buffers, pay.safe, pay.collar⟩
  exact ⟨finalPay, ⟨(later i hi).1.trans finalPay.refines, successor.2⟩,
    fits_reboxed (last := R.controls.ordinary) same.symm (fitMore i hi)⟩

/-- The later list law can retain the caller's larger room when the parent
is read on a covered box. The auxiliary ask intersects the two smaller rooms.
The selected successor covers the entire original caller box and its
reboxed requests retain the later relations.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,223–241`. -/
theorem PreparedListAnswers.exists_laterOnCoveredRoom
    (S : PreparedListAnswers V L G) (a : S.Answer) (part : Set (Fin v))
    (nonempty : part.Nonempty) (on : S.On a part)
    (parent : OrdinaryRoom n b) (parentCovered : parent.larger ⊆ (S.working a).controls.ordinary.larger)
    (R : ListRequest m n k v b)
    (later : ∀ e ∈ part, LaterRequestExtension (((S.working a).member e).withRoom parent) (R.member e))
    (fits : ∀ e ∈ part, OrdinaryRoomFits (L e).core
      (((S.working a).member e).withRoom R.controls.ordinary) (R.member e)) :
    ∃ a', S.On a' part ∧ (S.working a').controls.ordinary.larger = R.controls.ordinary.larger ∧
      (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ∀ e ∈ part,
        PaysFiniteRequest (R.member e) (((S.working a').member e).withRoom R.controls.ordinary) ∧
        LaterRequestExtension (((S.working a).member e).withRoom parent)
          (((S.working a').member e).withRoom R.controls.ordinary) ∧
        OrdinaryRoomFits (L e).core (((S.working a).member e).withRoom R.controls.ordinary)
          (((S.working a').member e).withRoom R.controls.ordinary) := by
  obtain ⟨a', on', room, joins, _, paid⟩ :=
    selectLaterOnCoveredRoom S.working S.On a part nonempty parent parentCovered R later fits (fun _ => True) (fun oldLater => by
      obtain ⟨next, onNext, pay, joined, keeps⟩ := S.later a part _ nonempty on oldLater
      exact ⟨next, onNext, pay, joined, keeps, trivial⟩)
  exact ⟨a', on', room, joins, paid⟩

/-- The covered-room successor retains its selected angular cap.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:34–77,223–241`. -/
theorem PreparedListAnswers.exists_laterCappedOnCoveredRoom
    (S : PreparedListAnswers V L G) (a : S.Answer) (part : Set (Fin v))
    (nonempty : part.Nonempty) (on : S.On a part)
    (parent : OrdinaryRoom n b) (parentCovered : parent.larger ⊆ (S.working a).controls.ordinary.larger)
    (R : ListRequest m n k v b) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (held : ∀ j ∈ (S.working a).controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ cap j)
    (later : ∀ e ∈ part, LaterRequestExtension (((S.working a).member e).withRoom parent) (R.member e))
    (fits : ∀ e ∈ part, OrdinaryRoomFits (L e).core
      (((S.working a).member e).withRoom R.controls.ordinary) (R.member e)) :
    ∃ a', S.On a' part ∧ (S.working a').controls.ordinary.larger = R.controls.ordinary.larger ∧
      (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
      (∀ j, (S.working a').controls.maximumJoinEpsilon j ≤ cap j) ∧
      ∀ e ∈ part,
        PaysFiniteRequest (R.member e) (((S.working a').member e).withRoom R.controls.ordinary) ∧
        LaterRequestExtension (((S.working a).member e).withRoom parent)
          (((S.working a').member e).withRoom R.controls.ordinary) ∧
        OrdinaryRoomFits (L e).core (((S.working a).member e).withRoom R.controls.ordinary)
          (((S.working a').member e).withRoom R.controls.ordinary) :=
  selectLaterOnCoveredRoom S.working S.On a part nonempty parent parentCovered R later fits
    (fun a' => ∀ j, (S.working a').controls.maximumJoinEpsilon j ≤ cap j)
    (fun oldLater => S.laterCapped a part _ nonempty on cap positive held oldLater)

/-- The covered-room successor of a joinless parent keeps the old order
bound chosen before the cap and the numerical request.
Source: `03-separation.tex:91–112,132–147,191–204`; `04-calculus.tex:34–77,494–537`. -/
theorem PreparedListAnswers.exists_laterBoundedCappedOnCoveredRoom
    (S : PreparedListAnswers V L G) (a : S.Answer) (part : Set (Fin v))
    (nonempty : part.Nonempty) (on : S.On a part) (joinless : (S.working a).controls.retainedJoins = ∅)
    (parent : OrdinaryRoom n b) (parentCovered : parent.larger ⊆ (S.working a).controls.ordinary.larger)
    (R₀ : ListRequest m n k v b) (limit : ℕ) :
    ∃ bound : ℕ, ∀ (cap : Fin m → ℝ), (∀ j, 0 < cap j) →
    ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ limit → R.controls.taylorOrder ≤ limit →
      (∀ e ∈ part, LaterRequestExtension (((S.working a).member e).withRoom parent) (R.member e)) →
      (∀ e ∈ part, OrdinaryRoomFits (L e).core (((S.working a).member e).withRoom R.controls.ordinary) (R.member e)) →
      ∃ a', S.On a' part ∧ (S.working a').controls.ordinary.larger = R.controls.ordinary.larger ∧
        (S.working a').controls.retainedJoins = R.controls.retainedJoins ∧
        ((S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound ∧
          ∀ j, (S.working a').controls.maximumJoinEpsilon j ≤ cap j) ∧
        ∀ e ∈ part,
          PaysFiniteRequest (R.member e) (((S.working a').member e).withRoom R.controls.ordinary) ∧
          LaterRequestExtension (((S.working a).member e).withRoom parent)
            (((S.working a').member e).withRoom R.controls.ordinary) ∧
          OrdinaryRoomFits (L e).core (((S.working a).member e).withRoom R.controls.ordinary)
            (((S.working a').member e).withRoom R.controls.ordinary) := by
  obtain ⟨bound, select⟩ := S.laterBoundedCapped a part nonempty on joinless R₀ limit
  refine ⟨bound, fun cap positive R joins items jet taylor later fits => ?_⟩
  exact selectLaterOnCoveredRoom S.working S.On a part nonempty parent parentCovered R later fits
    (fun a' => (S.working a').controls.jetOrder ≤ bound ∧ (S.working a').controls.taylorOrder ≤ bound ∧
      ∀ j, (S.working a').controls.maximumJoinEpsilon j ≤ cap j)
    (fun oldLater => select cap positive _ joins items jet taylor oldLater)

#print axioms PreparedListAnswers.exists_laterOnCoveredRoom
#print axioms PreparedListAnswers.exists_laterCappedOnCoveredRoom
#print axioms PreparedListAnswers.exists_laterBoundedCappedOnCoveredRoom

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
