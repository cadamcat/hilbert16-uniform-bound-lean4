import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticWindows
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSettledFloors
import Hilbert16.CleanRoom.Calculus.ScheduledSettledSelection
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
/-! # The active part of an analytic append

Only the last member needs an extra cleanup. If it is inactive the
old ceiling suffices. Otherwise its finite inventory determines the
room, order and reserve for all subsequent numerical choices in the
class. The earlier answer can then be read at the stronger side
guard and free angles without moving its backstep.
Source: `03-separation.tex:91–112,142–147,191–205`,
`04-calculus.tex:34–77,407–432,494–537,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  {c₀ : Fin v} {input : Fin s → Fin v} {H : RegularOperation T coeff} {rm : Room T H.domain}
  {S : PreparedListAnswerData V Y G} {place : Fin w → Option (Fin v)}

theorem AnalyticWindows.forList (windows : AnalyticWindows c₀ input H rm V G)
    (injective : Function.Injective place) (P : Set (Fin w))
    (previous : PacketRequest m n k b) (R₀ : ListRequest m n k w b) :
    ∃ (zone : Set (ComplexSpace n)) (cap : Fin m → ℝ) (bound : ℕ) (reserve : ℝ) (reserve0 : 0 ≤ reserve),
      IsOpen zone ∧ Blueprint.complexify b ∈ zone ∧ (∀ j, 0 < cap j) ∧
      ∀ R : ListRequest m n k w b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ P, R.items e = R₀.items e) →
        ∀ O : PacketRequest m n k b, O.retainedJoins = R.controls.retainedJoins →
          (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) →
          bound ≤ O.jetOrder → bound ≤ O.taylorOrder → closure O.ordinary.larger ⊆ zone →
          ∃ (side : ℝ) (angle : Fin m → ℝ) (pos : ∀ j, 0 < angle j), ∀ e ∈ P, place e = none →
            PreparedAnalyticOccurrenceFit (V := V) (G := G) c₀ input H rm
              (settledControls O side angle pos) ((analyticClosure H rm).next (R.member e)) reserve reserve0 := by
  by_cases used : ∃ e ∈ P, place e = none
  · obtain ⟨e, he, eq⟩ := used
    let close := analyticClosure H rm
    obtain ⟨zone, cap, bound, reserve, reserve0, opened, centre, pos, select⟩ :=
      windows R₀.controls (close.next (R₀.member e))
    refine ⟨zone, cap, bound, reserve, reserve0, opened, centre, pos, ?_⟩
    intro R joins same O retained held jet taylor inside
    have items : (R₀.member e).SameListItems (R.member e) := by
      rw [ListRequest.member, ListRequest.member, same e he]
      exact PacketRequest.withItems_sameListItems joins
    have words : (R.member e).derivatives = (R₀.member e).derivatives :=
      by
        change (R.items e).derivatives = (R₀.items e).derivatives
        rw [same e he]
    obtain ⟨side, angle, low, fit⟩ := select O (close.next (R.member e)) (retained.trans joins)
      (close.next_listItems items) (Finset.Subset.antisymm (close.next_words words.subset)
        (close.next_words words.symm.subset)) held jet taylor inside
    refine ⟨side, angle, low, fun i _ atLast => ?_⟩
    rw [injective (atLast.trans eq.symm)]
    exact fit
  · refine ⟨univ, previous.maximumJoinEpsilon, 0, 0, le_rfl, isOpen_univ, mem_univ _,
      previous.maximumJoinEpsilon_positive, fun _ _ _ O _ _ _ _ _ => ?_⟩
    exact ⟨O.minimumSideWeight, O.maximumJoinEpsilon, O.maximumJoinEpsilon_positive,
      fun i hi last => (used ⟨i, hi, last⟩).elim⟩

theorem _root_.Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData.Settlement.fittedAt
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
    (A B : PreparedListAnswerData.Settlement S) {part : Set (Fin v)} {R : ListRequest m n k v b}
    (asked : ∀ e ∈ part, LaterRequestExtension (((S.settle shape).working A).member e) (R.member e))
    (selected : S.FittedLater A.inner part R B.inner) :
    (S.settle shape).FittedLater A part R B := by
  obtain ⟨on, each, joins, fits⟩ := selected
  refine ⟨on, fun e he => ?_, joins, fits⟩
  have move := PreparedListAnswerData.Settlement.later shape B e
  have pays := (each e he).1.trans (pays_of_later move)
  exact ⟨pays, laterExtension_fromSettledContour (side := A.side) (cap := A.cap) (positive := A.positive)
    (laterExtension_trans (each e he).2 move) ((pays_of_later (asked e he)).trans pays)⟩

#print axioms AnalyticWindows.forList
#print axioms PreparedListAnswerData.Settlement.fittedAt

end Hilbert16.CleanRoom.PositiveAnalytic
