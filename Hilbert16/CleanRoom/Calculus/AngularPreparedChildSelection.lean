import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.AngularFiniteContourSchedule
import Hilbert16.CleanRoom.Calculus.AngularPreparedFullSeam
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
/-! # Selecting the next contour of the finite separation calculation

The earlier sibling numbers determine the required smallness. The
actual answer may narrow the new angles further, and reads the full
truncation with the same held joins. Source: 03-separation.tex:91–112,
142–147,1053–1115; 04-calculus.tex:504–534.
-/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ}

/-- The selected child uses the exact later cutoff reply. The fresh seam
is controlled by the prescribed earlier siblings of this prefix. -/
structure PreparedChildContourOn (V : ServedChart C) (near : Set (ComplexSpace n))
    (D : PacketData C) (P : PreparedScalarAnswers V.carrier C growth)
    (R : PacketRequest m n k b) (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (oldAngles : Fin m → ℝ) (numbers : ℝ → EarlierUpgradeNumbers) where
  answer : P.Answer
  angle : Fin m → ℝ
  epsilon : ℝ
  gap : ℝ
  precision : ℝ
  lead : ℝ
  phase : [] ∈ (P.working answer).derivatives
  backstep : R.backstep < (P.admission answer).backstep
  positive : ∀ j, 0 < angle j
  cap : ∀ j, angle j ≤ (P.admission answer).maximumJoinEpsilon j
  small : angle p ≤ epsilon
  gap_positive : 0 < gap
  precision_positive : 0 < precision
  lead_nonnegative : 0 ≤ lead
  retained : ∀ j ∈ R.retainedJoins, angle j = oldAngles j
  narrowed : ∀ j ∉ R.retainedJoins, 2 * angle j ≤ oldAngles j
  demands : (childRequestAt C R p ell a 1 one_pos).Refines (P.working answer)
  room : R.ordinary.larger ⊆ (P.working answer).ordinary.larger
  window : R.collarWindowConstant ≤ (P.working answer).collarWindowConstant
  joins : (P.working answer).retainedJoins = insert p R.retainedJoins
  cutoff : P.PreciseAtWithCutoffs answer angle 0 0
  seam : PreparedSuccessorCollarControlAtContours (V := V) (near := near) (growth := growth)
    R (childRequestAt C R p ell a 1 one_pos) p ell a hp epsilon gap precision lead lead
    (SelectedEarlierReady (earlierChildSet_finite C p ell a).toFinset numbers : TerminalWorkingPrefix D p ell → Prop)

/-- The selected answer fixes the finite phase request. The earlier
sibling estimates then choose angles within its numeric window. -/
theorem PreparedPhaseSelection.exists_childContourOn
    (V : ServedChart C) (near : Set (ComplexSpace n)) (D : PacketData C)
    (P : PreparedScalarAnswers V.carrier C growth) (parent : P.Answer)
    (p : Fin m) (ell : Space m) (a : ℝ) (hp : p.val + 1 < m)
    (chosen : PreparedPhaseSelection P parent (childRequestAt C (P.working parent) p ell a 1 one_pos))
    (cutoffs : ∀ angles, P.PreciseAtWithCutoffs chosen.answer angles 0 0)
    (oldAngles extra : Fin m → ℝ) (old0 : ∀ j, 0 < oldAngles j) (extra0 : ∀ j, 0 < extra j)
    (oldCap : ∀ j ∈ (P.working parent).retainedJoins, oldAngles j ≤ (P.working parent).maximumJoinEpsilon j)
    (freshBand : p ∉ (P.working parent).retainedJoins)
    (numbers : ℝ → EarlierUpgradeNumbers) :
    ∃ B : PreparedChildContourOn V near D P (P.working parent) p ell a hp oldAngles numbers,
      B.answer = chosen.answer ∧ ∀ j ∉ (P.working parent).retainedJoins, B.angle j ≤ extra j := by
  let R := P.working parent
  obtain ⟨ε, κ, clock, ε0, κ0, clock0, schedule⟩ :=
    exists_child_preparation_of_earlier_numbers (C := C) (p := p) (ell := ell) a (fun c _ => numbers c)
  obtain ⟨δ, δ0, gap⟩ := childGapAt (C := C) p ell a
  obtain ⟨angle, bounds, retained, narrowed⟩ := chosen.exists_angles oldAngles (fun j => min (extra j) ε)
    old0 (fun j => lt_min (extra0 j) ε0) oldCap
  have fresh := preparedSuccessorCollarControl_fullEarlier (V := V) (near := near)
    (growth := growth) (D := D) R a hp ε δ κ clock δ0 κ0 gap numbers (fun c hc => schedule c hc)
  let B : PreparedChildContourOn V near D P R p ell a hp oldAngles numbers :=
    ⟨chosen.answer, angle, ε, δ, κ, clock, chosen.phase, chosen.earlier_admission,
      fun j => (bounds j).1, fun j => (bounds j).2,
      ((narrowed p freshBand).2).trans (min_le_right _ _), δ0, κ0, clock0, retained,
      fun j hj => (narrowed j hj).1, chosen.refines, chosen.fit,
      (le_max_left R.collarWindowConstant (2 : ℝ)).trans chosen.paid.collar,
      chosen.joins, cutoffs angle, fresh⟩
  exact ⟨B, rfl, fun j hj => ((narrowed j hj).2).trans (min_le_left _ _)⟩

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
