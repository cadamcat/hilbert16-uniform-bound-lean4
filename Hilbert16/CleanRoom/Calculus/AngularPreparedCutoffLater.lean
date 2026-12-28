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
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.TrackedHistories
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
/-! # Later cutoff replies of a selected scalar

Select the later answer, then choose its fresh geometric angles below
its actual bounds. The inherited angles and the literal cutoff sources
belong to the same continuation. Source: 03-separation.tex:91–112,
142–147,1053–1115; 04-calculus.tex:42–77,504–537.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C} {V : ServedChart C}
  {growth : PacketRequest m n k b → ℝ} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- The selected later answer and its cutoff reply at the nested angles.
The upper angle bounds of unselected joins may shrink in that answer. -/
theorem PreparedScalarAnswers.exists_cutoffLaterAt
    (P : PreparedScalarAnswers carrier Out growth)
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0)
    (a : P.Answer) (R' : PacketRequest m n k b) (eps extra : Fin m → ℝ)
    (eps0 : ∀ j, 0 < eps j) (extra0 : ∀ j, 0 < extra j)
    (epsBound : ∀ j ∈ (P.working a).retainedJoins, eps j ≤ (P.working a).maximumJoinEpsilon j)
    (later : LaterRequestExtension (P.working a) R')
    (fit : OrdinaryRoomFits Out ((P.working a).withRoom R'.ordinary) R') :
    let R := P.working a
    let Q := withPhase R' (R.backstep + 1)
    ∃ (a' : P.Answer) (angle : Fin m → ℝ),
      let W := P.working a'
      PaysFiniteRequest Q W ∧ LaterRequestExtension R W ∧ W.retainedJoins = R'.retainedJoins ∧
      R'.ordinary.larger ⊆ W.ordinary.larger ∧ OrdinaryRoomFits Out (R.withRoom R'.ordinary) W ∧
      (∀ j, 0 < angle j ∧ angle j ≤ W.maximumJoinEpsilon j) ∧
      (∀ j ∈ R.retainedJoins, angle j = eps j) ∧
      (∀ j ∉ R.retainedJoins, 2 * angle j ≤ eps j ∧ angle j ≤ extra j) ∧
      R.backstep < (P.admission a').backstep ∧ [] ∈ W.derivatives ∧
      P.PreciseAtWithCutoffs a' angle 0 0 := by
  dsimp only
  let R := P.working a
  let Q := withPhase R' (R.backstep + 1)
  obtain ⟨a', payment, extension, joins, fits⟩ := P.later a Q (withPhase_later _ later)
  obtain ⟨room, ordinary⟩ := fits (withPhase_fits _ fit)
  let W := P.working a'
  let angle j := if j ∈ R.retainedJoins then eps j
    else min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j)
  have exactCap (j : Fin m) (held : j ∈ R.retainedJoins) : R.maximumJoinEpsilon j = W.maximumJoinEpsilon j :=
    le_antisymm (extension.2.1 j held) (extension.1.2.2.2.2.2.1 j)
  refine ⟨a', angle, payment, extension, joins, room, ordinary, ?_, ?_, ?_, ?_, ?_, cutoffs a' angle⟩
  · intro j
    by_cases held : j ∈ R.retainedJoins
    · simp only [angle, ite_eq_left held]
      exact ⟨eps0 j, (epsBound j held).trans_eq (exactCap j held)⟩
    · simp only [angle, ite_eq_right held]
      exact ⟨lt_min (lt_min (W.maximumJoinEpsilon_positive j) (half_pos (eps0 j))) (extra0 j),
        (min_le_left _ _).trans (min_le_left _ _)⟩
  · intro j held
    exact ite_eq_left held
  · intro j free
    change j ∉ R.retainedJoins at free
    have small : min (min (W.maximumJoinEpsilon j) (eps j / 2)) (extra j) ≤ eps j / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    simp only [angle, ite_eq_right free]
    exact ⟨by linarith only [small], min_le_right _ _⟩
  · have step := (refines_iff.mp payment.refines).1.backstep
    have large : max R'.backstep (R.backstep + 1) ≤ W.backstep := step
    change R.backstep < W.backstep + P.reserve a'
    linarith [le_max_right R'.backstep (R.backstep + 1), P.reserve_nonnegative a']
  · exact payment.refines.2.2.1 (Finset.mem_insert_self _ _)

/-- Every actual scalar projection of the selected list pays the
cutoff receipt required by the numerical later selection. -/
theorem PreparedListAnswers.exists_scalarCutoffLaterAt
    (S : PreparedListAnswers V Y G) (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (e : Fin v) :
    ∀ a angles, (S.scalar shape (X := V.carrier) rfl e).PreciseAtWithCutoffs a angles 0 0 :=
  S.scalar_cutoffs shape e

#print axioms PreparedScalarAnswers.exists_cutoffLaterAt
#print axioms PreparedListAnswers.exists_scalarCutoffLaterAt

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
