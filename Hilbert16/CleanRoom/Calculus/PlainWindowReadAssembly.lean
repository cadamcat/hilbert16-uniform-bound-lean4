import Hilbert16.CleanRoom.Calculus.PlainWindowBandReads
/-! # Common bounds for the plain reads of finitely many analytic operands -/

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

end Hilbert16.CleanRoom.PositiveAnalytic
