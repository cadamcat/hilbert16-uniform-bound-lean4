import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
/-! # Selecting the numerical controls of an old answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (law : ListAnswers V L G)

/-- The selected member class fixes the numerical class of the
list, with the finite items replaced by those of the class model.
Source: `04-calculus.tex:34–77,223–241`.
-/
theorem _root_.Hilbert16.Blueprint.PacketRequest.SameBeforeCeiling.controlsWithClassItems
    {W : ListRequest m n k v b} {model : PacketRequest m n k b} {e : Fin v}
    (h : model.SameBeforeCeiling (W.member e)) : model.SameBeforeCeiling (W.controls.withItems model) :=
  ⟨rfl, h.retainedJoins, rfl, rfl, rfl, rfl, h.jetOrder, h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary, rfl⟩

/-- Finite initial selection with all angles capped and a prescribed
working backstep margin. -/
def CappedInitialClass [NeZero v] {Answer : Type}
    (working : Answer → ListRequest m n k v b) (on : Answer → Set (Fin v) → Prop)
    (good : Answer → GoodSweeps V.chart) (R : PacketRequest m n k b) : Prop :=
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw →
        ∃ (room : Set (ComplexSpace n)) (bound : ℕ) (model : PacketRequest m n k b),
          IsOpen room ∧ complexify b ∈ room ∧
          ∀ (cap : Fin m → ℝ), (∀ j, 0 < cap j) →
          ∀ (reserve : ℝ), 0 ≤ reserve →
          ∀ Q, Rw.SameBeforeCeiling Q →
          (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ min (ceiling j) (cap j)) →
          ∃ (a : Answer) (W : PacketRequest m n k b), on a univ ∧
            (∀ e, (working a).member e = W) ∧
            LaterRequestExtension Q W ∧ W.retainedJoins = Q.retainedJoins ∧
            model.SameBeforeCeiling ((working a).member 0) ∧
            (∀ j, (working a).controls.maximumJoinEpsilon j ≤ cap j) ∧
            Q.backstep + reserve < (working a).controls.backstep ∧
            (working a).controls.jetOrder ≤ bound ∧ (working a).controls.taylorOrder ≤ bound ∧
            (good a).sweeps.order ≤ bound ∧ room ⊆ (working a).controls.ordinary.larger ∧
            closure model.ordinary.larger ⊆ (good a).sweeps.near

/-- After the old word class is chosen, cap the unheld angles and add
the physical reserve to the backstep. Every held angle already below
the class cap survives at its requested value.
Source: `03-separation.tex:91–112,142–147,191–205`; `04-calculus.tex:34–77`.
-/
theorem initialCappedClass_of_selection [NeZero v] {Answer : Type}
    (working : Answer → ListRequest m n k v b) (on : Answer → Set (Fin v) → Prop)
    (good : Answer → GoodSweeps V.chart)
    (fits : ∀ a, closure (working a).controls.ordinary.larger ⊆ (good a).sweeps.near)
    (orders : ∀ a, (good a).sweeps.order ≤ (working a).controls.jetOrder)
    (initial : ∀ R : PacketRequest m n k b, ∃ ceiling : Fin m → ℝ, (∀ j, 0 < ceiling j) ∧
      ∀ Rw : PacketRequest m n k b, R.SameItems Rw → ∃ room : Set (ComplexSpace n), IsOpen room ∧
      complexify b ∈ room ∧ ∃ bound : ℕ, ∃ W₀ : PacketRequest m n k b,
        ∀ R', Rw.SameBeforeCeiling R' → (∀ j ∈ R'.retainedJoins, R'.maximumJoinEpsilon j ≤ ceiling j) →
          ∃ a W, on a univ ∧ (∀ e, (working a).member e = W) ∧ LaterRequestExtension R' W ∧
            W.retainedJoins = R'.retainedJoins ∧ room ⊆ W.ordinary.larger ∧ W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧
            W₀.SameBeforeCeiling W)
    (R : PacketRequest m n k b) : CappedInitialClass working on good R := by
  classical
  obtain ⟨ceiling, positive, initial⟩ := initial R
  refine ⟨ceiling, positive, fun Rw items => ?_⟩
  obtain ⟨room, opened, germ, bound, model, answer⟩ := initial Rw items
  refine ⟨room, bound, model, opened, germ, fun cap cap0 reserve reserve0 Q cls below => ?_⟩
  let low := Q.lowerAngles cap cap0
  let Q' := low.withBackstep (Q.backstep + reserve + 1) (by change Q.backstep ≤ Q.backstep + reserve + 1; linarith)
  have before : Q.SameBeforeCeiling Q' :=
    (Q.sameBeforeCeiling_lowerAngles cap cap0).trans
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have capAll (j : Fin m) : Q'.maximumJoinEpsilon j ≤ cap j := Q.lowerAngles_below cap cap0 j
  have small : ∀ j ∈ Q'.retainedJoins, Q'.maximumJoinEpsilon j ≤ ceiling j :=
    fun j h => (min_le_left _ _).trans ((below j h).trans (min_le_left _ _))
  have extend : LaterRequestExtension Q Q' := by
    refine ⟨?_, fun j h => le_min le_rfl ((below j h).trans (min_le_right _ _)),
      fun _ h => h, le_rfl, le_rfl, fun _ h absent => (absent h).elim, fun _ h _ => h⟩
    refine (Q.pays_lowerAngles cap cap0).refines.trans ?_
    exact ⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
      subset_rfl, le_rfl, le_rfl, by change Q.backstep ≤ Q.backstep + reserve + 1; linarith,
      subset_rfl, subset_rfl, fun _ h => h⟩
  obtain ⟨a, W, on, members, later', joins, roomFit, jet, taylor, same⟩ := answer Q' (cls.trans before) small
  have later := laterExtension_trans extend later'
  have beforeW : model.SameBeforeCeiling ((working a).member 0) := by rw [members 0]; exact same
  have jetW : (working a).controls.jetOrder ≤ bound := by rw [← members 0] at jet; exact jet
  have taylorW : (working a).controls.taylorOrder ≤ bound := by rw [← members 0] at taylor; exact taylor
  have allAngles (j : Fin m) : (working a).controls.maximumJoinEpsilon j ≤ cap j := by
    have le := (refines_iff.mp later'.1).1.angle j
    rw [← members 0] at le
    exact le.trans (capAll j)
  have long : Q.backstep + reserve < (working a).controls.backstep := by
    have le := (refines_iff.mp later'.1).1.backstep
    rw [← members 0] at le
    change Q.backstep + reserve + 1 ≤ (working a).controls.backstep at le
    linarith
  refine ⟨a, W, on, members, later, joins, beforeW, allAngles, long, jetW, taylorW, (orders a).trans jetW, ?_, ?_⟩
  · rw [← members 0] at roomFit
    exact roomFit
  · rw [← beforeW.ordinary]
    exact fits a


/-- The immediate list reply supplies the selected capped class. -/
theorem ListAnswers.initialCappedClass [NeZero v] (short : law.ShortWindows)
    (R : PacketRequest m n k b) :
    ∃ (ceiling : Fin m → ℝ), (∀ j, 0 < ceiling j) ∧
      ∀ Rw, R.SameItems Rw →
        ∃ (room : Set (ComplexSpace n)) (bound : ℕ) (model : PacketRequest m n k b),
          IsOpen room ∧ complexify b ∈ room ∧
          ∀ (cap : Fin m → ℝ), (∀ j, 0 < cap j) →
          ∀ (reserve : ℝ), 0 ≤ reserve →
          ∀ Q, Rw.SameBeforeCeiling Q →
          (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ min (ceiling j) (cap j)) →
          ∃ (a : law.Answer) (W : PacketRequest m n k b), law.On a univ ∧
            (∀ e, (law.working a).member e = W) ∧
            LaterRequestExtension Q W ∧ W.retainedJoins = Q.retainedJoins ∧
            model.SameBeforeCeiling ((law.working a).member 0) ∧
            (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap j) ∧
            Q.backstep + reserve < (law.working a).controls.backstep ∧
            (law.working a).controls.jetOrder ≤ bound ∧ (law.working a).controls.taylorOrder ≤ bound ∧
            (law.good a).sweeps.order ≤ bound ∧ room ⊆ (law.working a).controls.ordinary.larger ∧
            closure model.ordinary.larger ⊆ (law.good a).sweeps.near :=
  initialCappedClass_of_selection law.working law.On law.good short.fits (fun a => (short.orders a).1) law.initial R

#print axioms ListAnswers.initialCappedClass

end Hilbert16.CleanRoom.JointGrowth
