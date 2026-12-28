import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularBandReads
import Hilbert16.CleanRoom.Calculus.PlainWindowBandReads
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialBandReads
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # Common bounds for the plain reads of finitely many analytic operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {order jets : ℕ}
  {power side back lead : ℝ} {K : Fin s → PacketCore Tag F n b} {join : Fin m → ℝ} {room : Set (ComplexSpace n)}

/-- A stronger admission and a longer lead can read all the same plain targets. -/
theorem PlainWindowBandReadsIn.mono {side' back' lead' : ℝ} {join' : Fin m → ℝ} {jets' : ℕ}
    {room' : Set (ComplexSpace n)}
    (law : PlainWindowBandReadsIn D mark order power K R side back join jets room lead)
    (sideFit : side ≤ side') (backFit : back ≤ back') (leadFit : lead ≤ lead')
    (joinFit : ∀ j, join' j ≤ join j) (jetFit : jets ≤ jets') (roomFit : room' ⊆ room) :
    PlainWindowBandReadsIn D mark order power K R side' back' join' jets' room' lead' := by
  intro n₁ b₁ Q κ ref sideRoom joins jet taylor shorter angular tuned explicit inner less powers near X box
  obtain ⟨start, M, named, M0, estimates⟩ :=
    law ref (sideFit.trans sideRoom) (fun j => (joins j).trans (joinFit j))
      (jetFit.trans jet) (jetFit.trans taylor) shorter angular tuned explicit inner less powers X
      (box.trans roomFit)
  refine ⟨start, M, named, M0, fun ε positive => ?_⟩
  obtain ⟨far, common, read⟩ := estimates ε positive
  exact ⟨far, common, fun a ready step backStep leads before =>
    read a ready step (backFit.trans backStep) leads ((add_le_add_right leadFit _).trans_lt before)⟩

/-- Finitely many scalar reads at the same trials give one bound and common
start and target thresholds. The representatives retain the common marks.
Source: `03-separation.tex:91–147`; `04-calculus.tex:197–205,540–605`. -/
theorem plainWindowBandReadsIn_of_members
    (reads : ∀ e, PlainWindowBandReadsIn D mark order power (fun _ : Fin 1 => K e) R side back join jets room lead) :
    PlainWindowBandReadsIn D mark order power K R side back join jets room lead := by
  classical
  intro n₁ b₁ Q κ ref sideFit joins jet taylor shorter angular tuned explicit inner less powers near X box
  choose starts bound common positive estimate using fun e =>
    reads e ref sideFit joins jet taylor shorter angular tuned explicit inner less powers X box
  obtain ⟨start, startCommon, startReady⟩ := exists_commonFar_finite ref starts common
  let M := 1 + ∑ e, bound e
  have total : 0 ≤ ∑ e, bound e := Finset.sum_nonneg fun e _ => (positive e).le
  have dominates (e : Fin s) : bound e ≤ M :=
    (Finset.single_le_sum (fun e _ => (positive e).le) (Finset.mem_univ e)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨start, M, startCommon, add_pos_of_pos_of_nonneg one_pos total, fun ε ε0 => ?_⟩
  choose targets targetCommon read using fun e => estimate e ε ε0
  obtain ⟨far, commonFar, farReady⟩ := exists_commonFar_finite ref targets targetCommon
  refine ⟨far, commonFar, fun a ready step backStep leadAt before e => ?_⟩
  obtain ⟨rep, band⟩ := read e a (farReady e _ _ ready) step backStep
    (leadAt.mono (startReady e)) before (0 : Fin 1)
  exact ⟨rep, band.weaken (dominates e)⟩

/-- The finite set of native requests chooses common admission constants
and a neighbourhood before the family. At a retained join the combined ceiling
keeps every member's ratio to the request.
Source: `03-separation.tex:91–147`; `04-calculus.tex:46–77,299–303`. -/
theorem exists_plainWindowBandReadsIn_of_members
    (rooms : Fin s → Set (ComplexSpace n))
    (single : ∀ e, ∃ (side back lead : ℝ) (join : Fin m → ℝ) (jets : ℕ),
      (∀ j, 0 < join j ∧ (j ∈ R.retainedJoins → R.maximumJoinEpsilon j ≤ 16 * join j)) ∧
        PlainWindowBandReadsIn D mark order power (fun _ : Fin 1 => K e) R side back join jets (rooms e) lead) :
    ∃ (side back lead : ℝ) (join : Fin m → ℝ) (jets : ℕ),
      (∀ j, 0 < join j ∧ (j ∈ R.retainedJoins → R.maximumJoinEpsilon j ≤ 16 * join j)) ∧
        PlainWindowBandReadsIn D mark order power K R side back join jets (⋂ e, rooms e) lead := by
  classical
  choose side back lead join jets ratio read using single
  let cap (j : Fin m) (e : Option (Fin s)) : ℝ :=
    e.elim (max 1 (R.maximumJoinEpsilon j)) (fun e => join e j)
  let commonJoin (j : Fin m) : ℝ := Finset.univ.inf' (Finset.univ_nonempty) (cap j)
  have capPositive (j : Fin m) (e : Option (Fin s)) : 0 < cap j e := by
    cases e with
    | none => exact one_pos.trans_le (le_max_left _ _)
    | some e => exact (ratio e j).1
  have commonRatio (j : Fin m) (retained : j ∈ R.retainedJoins) :
      R.maximumJoinEpsilon j / 16 ≤ commonJoin j := by
    refine (Finset.le_inf'_iff _ _).mpr fun e _ => (div_le_iff₀ (by norm_num)).mpr ?_
    cases e with
    | none =>
      change R.maximumJoinEpsilon j ≤ max 1 (R.maximumJoinEpsilon j) * 16
      linarith [le_max_left (1 : ℝ) (R.maximumJoinEpsilon j), le_max_right (1 : ℝ) (R.maximumJoinEpsilon j)]
    | some e => simpa [cap, mul_comm] using (ratio e j).2 retained
  have sumLe (f : Fin s → ℝ) (e : Fin s) : f e ≤ ∑ a, |f a| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun a _ => abs_nonneg (f a)) (Finset.mem_univ e))
  refine ⟨∑ e, |side e|, ∑ e, |back e|, ∑ e, |lead e|, commonJoin, ∑ e, jets e, ?_, ?_⟩
  · intro j
    refine ⟨(Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun e _ => capPositive j e), fun held => ?_⟩
    simpa [mul_comm] using (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mp (commonRatio j held)
  · apply plainWindowBandReadsIn_of_members
    intro e
    exact PlainWindowBandReadsIn.mono (read e) (sumLe side e) (sumLe back e) (sumLe lead e)
      (fun j => Finset.inf'_le _ (Finset.mem_univ (some e)))
      (Finset.single_le_sum (fun a _ => Nat.zero_le (jets a)) (Finset.mem_univ e))
      (iInter_subset rooms e)

#print axioms plainWindowBandReadsIn_of_members
#print axioms exists_plainWindowBandReadsIn_of_members

end Hilbert16.CleanRoom.PositiveAnalytic
