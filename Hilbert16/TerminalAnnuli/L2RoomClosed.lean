import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L2Room
import Hilbert16.TerminalAnnuli.LogField
/-!
# Room of logarithmic fields around limiting centers

The room of the logarithmic field persists when the ordinary block of the
center is only at distance at most the factor radius from the factor center,
as happens for limits of actual ordinary blocks, provided the profile and
state blocks of the factor center are controlled as they are by any actual
point.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

/-- The logarithmic field has room around centers with non-strict bounds. -/
theorem logField_room_closed {nL nR r k : ℕ} (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (F : BoundedAnalyticField (k + r + 1)) (Amax : ℝ) (hA : 0 < Amax)
    (c : ComplexSpace (k + r + 1)) (ρ : ℝ) (hρ : 0 < ρ) (hroom : ball c (2 * ρ) ⊆ F.domain)
    (ord0 : Space k) (ε : ℝ)
    (hcu : ∀ l, ‖(ord0 l : ℂ) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ ≤ ρ)
    (hcv : ∀ l, ‖c (Fin.castAdd 1 (Fin.natAdd k l))‖ ≤ ρ + ε)
    (hcw : ‖c (Fin.natAdd (k + r) 0)‖ ≤ ρ)
    (βmax ρη ρX Rz : ℝ) (hβ : ∀ j, |(β j : ℝ)| ≤ βmax)
    (hβnn : 0 ≤ βmax)
    (hρη : ρη ≤ ρ) (hρX : ρX * Real.exp (βmax * Rz) + ε < ρ)
    (A0c : ℝ) (hAmax : |A0c| + ρη ≤ Amax)
    (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ) (η : ComplexSpace (k + 1))
    (hE : ‖E‖ < ρX) (hH : ‖H‖ < ρX) (hz : ‖z‖ < Rz)
    (hη : ‖η - complexify (Fin.snoc (α := fun _ => ℝ) ord0 A0c : Space (k + 1))‖ < ρη) :
    Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η ∈
      (logField σ β F Amax hA).domain := by
  have hη_coord : ∀ l, ‖η l - (((Fin.snoc (α := fun _ => ℝ) ord0 A0c : Space (k + 1)) l : ℝ) : ℂ)‖
      < ρη := fun l => lt_of_le_of_lt (norm_le_pi_norm (η - complexify
        (Fin.snoc (α := fun _ => ℝ) ord0 A0c : Space (k + 1))) l) hη
  have hExp : ∀ j, ‖Complex.exp ((β j : ℂ) * z)‖ ≤ Real.exp (βmax * Rz) := by
    intro j
    have h1 := norm_cexp_le (β j : ℝ) z
    simp only [Complex.ofReal_ratCast] at h1
    refine h1.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul (hβ j) hz.le (norm_nonneg _) ((abs_nonneg _).trans (hβ j))
  have hρX0 : 0 ≤ ρX := (norm_nonneg E).trans hE.le
  have hprof : ∀ j, ‖logProfiles σ β E H z j‖ ≤ ρX * Real.exp (βmax * Rz) := by
    intro j
    simp only [logProfiles, norm_mul]
    have hEH : ‖Sum.elim E H (σ.symm j)‖ ≤ ρX := by
      rcases σ.symm j with i | i
      · exact (norm_le_pi_norm E i).trans hE.le
      · exact (norm_le_pi_norm H i).trans hH.le
    exact mul_le_mul hEH (hExp j) (norm_nonneg _) hρX0
  have hord : ∀ l, ‖η (Fin.castSucc l) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ < 2 * ρ := by
    intro l
    have h2 := hη_coord (Fin.castSucc l)
    simp only [Fin.snoc_castSucc] at h2
    calc ‖η (Fin.castSucc l) - c (Fin.castAdd 1 (Fin.castAdd r l))‖
        ≤ ‖η (Fin.castSucc l) - (ord0 l : ℂ)‖ +
            ‖(ord0 l : ℂ) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρη + ρ := add_lt_add_of_lt_of_le h2 (hcu l)
      _ ≤ 2 * ρ := by linarith
  have hlast : ‖(0 : ℂ) - c (Fin.natAdd (k + r) 0)‖ < 2 * ρ := by
    rw [zero_sub, norm_neg]
    linarith
  have hXc : ∀ (Xc : ComplexSpace r), (∀ j, ‖Xc j‖ ≤ ρX * Real.exp (βmax * Rz)) →
      ∀ l, ‖Xc l - c (Fin.castAdd 1 (Fin.natAdd k l))‖ < 2 * ρ := by
    intro Xc hXc l
    calc ‖Xc l - c (Fin.castAdd 1 (Fin.natAdd k l))‖
        ≤ ‖Xc l‖ + ‖c (Fin.castAdd 1 (Fin.natAdd k l))‖ := norm_sub_le _ _
      _ ≤ ρX * Real.exp (βmax * Rz) + (ρ + ε) := add_le_add (hXc l) (hcv l)
      _ < 2 * ρ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · show ‖wAmp nL nR k (Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η)‖ < Amax
    rw [wAmp_append]
    have h := hη_coord (Fin.last k)
    simp only [Fin.snoc_last] at h
    calc ‖η (Fin.last k)‖ ≤ ‖η (Fin.last k) - (A0c : ℂ)‖ + ‖(A0c : ℂ)‖ := by
          have := norm_add_le (η (Fin.last k) - (A0c : ℂ)) (A0c : ℂ)
          simpa using this
      _ < ρη + |A0c| := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact add_lt_add_of_lt_of_le h le_rfl
      _ ≤ Amax := by linarith
  · show logArgs σ β _ ∈ F.domain
    apply hroom
    simp only [logArgs, wOrd_append, wLeft_append, wRight_append, wState_append]
    exact append3_dist_lt _ _ _ c (by linarith) hord (hXc _ hprof) hlast
  · show logArgs0 _ ∈ F.domain
    apply hroom
    simp only [logArgs0, wOrd_append]
    exact append3_dist_lt _ _ _ c (by linarith) hord
      (hXc 0 (fun j => by simp; positivity)) hlast

#print axioms logField_room_closed

end Hilbert16.TerminalAnnuli
