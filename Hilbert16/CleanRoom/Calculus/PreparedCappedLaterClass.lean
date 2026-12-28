import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
/-! # Old later answers below a chosen angular ceiling -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (law : PreparedListAnswers V L G)

/-- Lower the angles of a later request outside the parent's retained
joins. Every member keeps its old items and its requested ordinary room.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:34–77`. -/
theorem exists_cappedLaterListRequestAt (old : ListRequest m n k v b) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (held : ∀ j ∈ old.controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ cap j)
    (later : ∀ e ∈ P, LaterRequestExtension (old.member e) (R.member e)) :
    ∃ Q : ListRequest m n k v b,
      Q.items = R.items ∧ R.controls.SameBeforeCeiling Q.controls ∧
      (∀ j, Q.controls.maximumJoinEpsilon j ≤ cap j) ∧
      ∀ e ∈ P, PaysFiniteRequest (R.member e) (Q.member e) ∧
        LaterRequestExtension (old.member e) (Q.member e) ∧
        (OrdinaryRoomFits (L e).core ((old.member e).withRoom R.controls.ordinary) (R.member e) →
          OrdinaryRoomFits (L e).core ((old.member e).withRoom Q.controls.ordinary) (Q.member e)) := by
  let Q : ListRequest m n k v b := ⟨R.controls.lowerAngles cap positive, R.items⟩
  refine ⟨Q, rfl, R.controls.sameBeforeCeiling_lowerAngles cap positive,
    R.controls.lowerAngles_below cap positive, fun e he => ?_⟩
  let pay := (R.member e).pays_lowerAngles cap positive
  have extension := later e he
  refine ⟨pay, ⟨extension.1.trans pay.refines, ?_, extension.2.2⟩, fun fits => fits⟩
  intro j hj
  exact le_min (extension.2.1 j hj) ((extension.2.1 j hj).trans (held j hj))

/-- The capped request of a selected old answer. -/
theorem exists_cappedLaterListRequest (a : law.Answer) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (held : ∀ j ∈ (law.working a).controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ cap j)
    (later : ∀ e ∈ P, LaterRequestExtension ((law.working a).member e) (R.member e)) :
    ∃ Q : ListRequest m n k v b,
      Q.items = R.items ∧ R.controls.SameBeforeCeiling Q.controls ∧
      (∀ j, Q.controls.maximumJoinEpsilon j ≤ cap j) ∧
      ∀ e ∈ P, PaysFiniteRequest (R.member e) (Q.member e) ∧
        LaterRequestExtension ((law.working a).member e) (Q.member e) ∧
        (OrdinaryRoomFits (L e).core (((law.working a).member e).withRoom R.controls.ordinary) (R.member e) →
          OrdinaryRoomFits (L e).core (((law.working a).member e).withRoom Q.controls.ordinary) (Q.member e)) :=
  exists_cappedLaterListRequestAt (L := L) (law.working a) P R cap positive held later

/-- The selected old answer stays below a chosen cap if the parent's
retained angles already obey it. The unheld angles can be lowered before
asking the old selector, with the same finite demands and ordinary fit.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:34–77,223–241`. -/
theorem PreparedListAnswers.laterCapped (a : law.Answer) (P : Set (Fin v)) (R : ListRequest m n k v b)
    (some : P.Nonempty) (on : law.On a P)
    (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (held : ∀ j ∈ (law.working a).controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ cap j)
    (later : ∀ e ∈ P, LaterRequestExtension ((law.working a).member e) (R.member e)) :
    ∃ a', law.On a' P ∧
      (∀ e ∈ P, PaysFiniteRequest (R.member e) ((law.working a').member e) ∧
        LaterRequestExtension ((law.working a).member e) ((law.working a').member e)) ∧
      (law.working a').controls.retainedJoins = R.controls.retainedJoins ∧
      ((∀ e ∈ P, OrdinaryRoomFits (L e).core (((law.working a).member e).withRoom R.controls.ordinary) (R.member e)) →
        R.controls.ordinary.larger ⊆ (law.working a').controls.ordinary.larger ∧
        ∀ e ∈ P, OrdinaryRoomFits (L e).core (((law.working a).member e).withRoom R.controls.ordinary)
          ((law.working a').member e)) ∧
      ∀ j, (law.working a').controls.maximumJoinEpsilon j ≤ cap j := by
  obtain ⟨Q, _, same, small, pay⟩ := exists_cappedLaterListRequest law a P R cap positive held later
  obtain ⟨a', on', paid, joins, keep⟩ := law.later a P Q some on fun e he => (pay e he).2.1
  obtain ⟨e, he⟩ := some
  refine ⟨a', on', fun x hx => ⟨(pay x hx).1.trans (paid x hx).1, (paid x hx).2⟩,
    joins.trans same.retainedJoins, ?_, ?_⟩
  · intro fits
    rw [← same.ordinary]
    exact keep fun x hx => (pay x hx).2.2 (fits x hx)
  · intro j
    have below := (paid e he).1.refines.2.2.2.2.2.1 j
    exact below.trans (small j)

/-- At a joinless parent the old order bound is available before the cap
and the numerical request. Lowering its angles preserves the bound and
all conditional ordinary room receipts of the selected answer.
Source: `03-separation.tex:91–112,132–147`; `04-calculus.tex:34–77,223–241`. -/
theorem PreparedListAnswers.laterBoundedCapped (a : law.Answer) (P : Set (Fin v))
    (some : P.Nonempty) (on : law.On a P) (joinless : (law.working a).controls.retainedJoins = ∅)
    (R₀ : ListRequest m n k v b) (T : ℕ) :
    ∃ bound : ℕ, ∀ (cap : Fin m → ℝ), (∀ j, 0 < cap j) →
    ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
      (∀ e ∈ P, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
      (∀ e ∈ P, LaterRequestExtension ((law.working a).member e) (R.member e)) →
      ∃ a', law.On a' P ∧
        (∀ e ∈ P, PaysFiniteRequest (R.member e) ((law.working a').member e) ∧
          LaterRequestExtension ((law.working a).member e) ((law.working a').member e)) ∧
        (law.working a').controls.retainedJoins = R.controls.retainedJoins ∧
        ((∀ e ∈ P, OrdinaryRoomFits (L e).core (((law.working a).member e).withRoom R.controls.ordinary) (R.member e)) →
          R.controls.ordinary.larger ⊆ (law.working a').controls.ordinary.larger ∧
          ∀ e ∈ P, OrdinaryRoomFits (L e).core (((law.working a).member e).withRoom R.controls.ordinary)
            ((law.working a').member e)) ∧
        (law.working a').controls.jetOrder ≤ bound ∧ (law.working a').controls.taylorOrder ≤ bound ∧
        ∀ j, (law.working a').controls.maximumJoinEpsilon j ≤ cap j := by
  obtain ⟨bound, select⟩ := law.later_bounded a P some on joinless R₀ T
  refine ⟨bound, fun cap positive R joins items jet taylor later => ?_⟩
  have held : ∀ j ∈ (law.working a).controls.retainedJoins, R.controls.maximumJoinEpsilon j ≤ cap j := by
    simp [joinless]
  obtain ⟨Q, sameItems, same, small, pay⟩ := exists_cappedLaterListRequest law a P R cap positive held later
  obtain ⟨a', on', paid, joins', keep, jet', taylor'⟩ := select Q (same.retainedJoins.trans joins)
    (fun e he => (congrFun sameItems e).trans (items e he)) (same.jetOrder.le.trans jet)
    (same.taylorOrder.le.trans taylor) fun e he => (pay e he).2.1
  obtain ⟨e, he⟩ := some
  refine ⟨a', on', fun x hx => ⟨(pay x hx).1.trans (paid x hx).1, (paid x hx).2⟩,
    joins'.trans same.retainedJoins, ?_, jet', taylor', ?_⟩
  · intro fits
    rw [← same.ordinary]
    exact keep fun x hx => (pay x hx).2.2 (fits x hx)
  · intro j
    have below := (paid e he).1.refines.2.2.2.2.2.1 j
    exact below.trans (small j)

#print axioms PreparedListAnswers.laterCapped
#print axioms PreparedListAnswers.laterBoundedCapped

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
