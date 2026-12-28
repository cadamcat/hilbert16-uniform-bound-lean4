import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.L2Rates
import Hilbert16.TerminalAnnuli.LogField
import Hilbert16.TerminalAnnuli.LogSpec
/-!
# Partitions of profiles and the room of logarithmic fields

A finite set of profiles splits the profile index set into left and right
lists. The logarithmic field has its arguments in the doubled factor ball as
soon as the ordinary block is close to an actual ordinary block, the layer
amplitudes are small, and the state is bounded.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

/-- The number of left profiles. -/
def leftCount {r : ℕ} (S : Finset (Fin r)) : ℕ := Fintype.card {j // j ∈ S}

/-- The number of right profiles. -/
def rightCount {r : ℕ} (S : Finset (Fin r)) : ℕ := Fintype.card {j // j ∉ S}

/-- The partition of profiles into left and right lists. -/
def partitionEquiv {r : ℕ} (S : Finset (Fin r)) : Fin (leftCount S) ⊕ Fin (rightCount S) ≃ Fin r :=
  (Equiv.sumCongr (Fintype.equivFin {j // j ∈ S}).symm
    (Fintype.equivFin {j // j ∉ S}).symm).trans (Equiv.sumCompl (fun j => j ∈ S))

theorem partitionEquiv_inl {r : ℕ} (S : Finset (Fin r)) (i : Fin (leftCount S)) :
    partitionEquiv S (.inl i) ∈ S := by
  simp only [partitionEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Equiv.sumCompl_apply_inl]
  exact ((Fintype.equivFin {j // j ∈ S}).symm i).2

theorem partitionEquiv_inr {r : ℕ} (S : Finset (Fin r)) (i : Fin (rightCount S)) :
    partitionEquiv S (.inr i) ∉ S := by
  simp only [partitionEquiv, Equiv.trans_apply, Equiv.sumCongr_apply]
  exact ((Fintype.equivFin {j // j ∉ S}).symm i).2

/-- Norm bound for complex exponentials of real multiples of a small state. -/
theorem norm_cexp_le (b : ℝ) (z : ℂ) : ‖Complex.exp ((b : ℂ) * z)‖ ≤ Real.exp (|b| * ‖z‖) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  calc ((b : ℂ) * z).re ≤ ‖(b : ℂ) * z‖ := Complex.re_le_norm _
    _ = |b| * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Distance of a three-block vector from a center, block by block. -/
theorem append3_dist_lt {k r : ℕ} (u : ComplexSpace k) (v : ComplexSpace r) (w : ℂ)
    (c : ComplexSpace (k + r + 1)) {R : ℝ} (hR : 0 < R)
    (hu : ∀ l, ‖u l - c (Fin.castAdd 1 (Fin.castAdd r l))‖ < R)
    (hv : ∀ l, ‖v l - c (Fin.castAdd 1 (Fin.natAdd k l))‖ < R)
    (hw : ‖w - c (Fin.natAdd (k + r) 0)‖ < R) :
    Fin.append (Fin.append u v) (fun _ : Fin 1 => w) ∈ ball c R := by
  rw [mem_ball, dist_eq_norm]
  apply (pi_norm_lt_iff hR).mpr
  intro idx
  refine Fin.addCases (fun m => ?_) (fun m => ?_) idx
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) m
    · simpa using hu l
    · simpa using hv l
  · have hm : m = 0 := Subsingleton.elim _ _
    subst hm
    simpa using hw

/-- Block-wise distances of a point of a ball. -/
theorem append3_coord_lt {k r : ℕ} (u : Space k) (v : Space r) (w : ℝ)
    (c : ComplexSpace (k + r + 1)) {R : ℝ}
    (hq : complexify (Fin.append (Fin.append u v) (fun _ : Fin 1 => w)) ∈ ball c R) :
    (∀ l, ‖(u l : ℂ) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ < R) ∧
    (∀ l, ‖(v l : ℂ) - c (Fin.castAdd 1 (Fin.natAdd k l))‖ < R) ∧
    ‖(w : ℂ) - c (Fin.natAdd (k + r) 0)‖ < R := by
  rw [mem_ball, dist_eq_norm] at hq
  have h : ∀ idx, ‖complexify (Fin.append (Fin.append u v) (fun _ : Fin 1 => w)) idx - c idx‖ < R :=
    fun idx => lt_of_le_of_lt (norm_le_pi_norm (complexify (Fin.append (Fin.append u v)
      (fun _ : Fin 1 => w)) - c) idx) hq
  refine ⟨fun l => ?_, fun l => ?_, ?_⟩
  · simpa [complexify] using h (Fin.castAdd 1 (Fin.castAdd r l))
  · simpa [complexify] using h (Fin.castAdd 1 (Fin.natAdd k l))
  · simpa [complexify] using h (Fin.natAdd (k + r) 0)

/-- The room condition of the logarithmic field. -/
theorem logField_room {nL nR r k : ℕ} (σ : Fin nL ⊕ Fin nR ≃ Fin r) (β : Fin r → ℚ)
    (F : BoundedAnalyticField (k + r + 1)) (Amax : ℝ) (hA : 0 < Amax)
    (c : ComplexSpace (k + r + 1)) (ρ : ℝ) (hroom : ball c (2 * ρ) ⊆ F.domain)
    (ord0 : Space k) (X0 : Space r) (ε : ℝ)
    (hq : complexify (Fin.append (Fin.append ord0 X0) (fun _ : Fin 1 => (0 : ℝ))) ∈ ball c ρ)
    (hX0 : ∀ j, |X0 j| < ε) (βmax ρη ρX Rz : ℝ) (hβ : ∀ j, |(β j : ℝ)| ≤ βmax)
    (hβnn : 0 ≤ βmax)
    (hρη : ρη ≤ ρ / 2) (hρX : ρX * Real.exp (βmax * Rz) + ε ≤ ρ / 2)
    (A0c : ℝ) (hAmax : |A0c| + ρη ≤ Amax)
    (E : ComplexSpace nL) (H : ComplexSpace nR) (z : ℂ) (η : ComplexSpace (k + 1))
    (hE : ‖E‖ < ρX) (hH : ‖H‖ < ρX) (hz : ‖z‖ < Rz)
    (hη : ‖η - complexify (Fin.snoc (α := fun _ => ℝ) ord0 A0c : Space (k + 1))‖ < ρη) :
    Fin.append (Fin.append (Fin.append E H) (fun _ : Fin 1 => z)) η ∈
      (logField σ β F Amax hA).domain := by
  have hρ : 0 < ρ := lt_of_le_of_lt dist_nonneg (mem_ball.mp hq)
  obtain ⟨hcu, hcv, hcw⟩ := append3_coord_lt ord0 X0 0 c hq
  have hη_coord : ∀ l, ‖η l - (((Fin.snoc (α := fun _ => ℝ) ord0 A0c : Space (k + 1)) l : ℝ) : ℂ)‖
      < ρη := fun l => lt_of_le_of_lt (norm_le_pi_norm (η - complexify
        (Fin.snoc (α := fun _ => ℝ) ord0 A0c : Space (k + 1))) l) hη
  have hβmax : 0 ≤ βmax := hβnn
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
        ≤ ‖η (Fin.castSucc l) - (ord0 l : ℂ)‖ + ‖(ord0 l : ℂ) - c (Fin.castAdd 1 (Fin.castAdd r l))‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ρη + ρ := add_lt_add h2 (hcu l)
      _ ≤ 2 * ρ := by linarith
  have hlast : ‖(0 : ℂ) - c (Fin.natAdd (k + r) 0)‖ < 2 * ρ := by
    have := hcw
    simp only [Complex.ofReal_zero] at this
    linarith
  have hXc : ∀ (Xc : ComplexSpace r), (∀ j, ‖Xc j‖ ≤ ρX * Real.exp (βmax * Rz)) →
      ∀ l, ‖Xc l - c (Fin.castAdd 1 (Fin.natAdd k l))‖ < 2 * ρ := by
    intro Xc hXc l
    have hx0 := hX0 l
    calc ‖Xc l - c (Fin.castAdd 1 (Fin.natAdd k l))‖
        ≤ ‖Xc l‖ + ‖(X0 l : ℂ)‖ + ‖(X0 l : ℂ) - c (Fin.castAdd 1 (Fin.natAdd k l))‖ := by
          have h1 := norm_sub_le_norm_sub_add_norm_sub (Xc l) (X0 l : ℂ)
            (c (Fin.castAdd 1 (Fin.natAdd k l)))
          have h2 : ‖Xc l - (X0 l : ℂ)‖ ≤ ‖Xc l‖ + ‖(X0 l : ℂ)‖ := norm_sub_le _ _
          linarith
      _ < ρX * Real.exp (βmax * Rz) + ε + ρ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          exact add_lt_add (add_lt_add_of_le_of_lt (hXc l) hx0) (hcv l)
      _ ≤ 2 * ρ := by linarith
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

#print axioms logField_room

end Hilbert16.TerminalAnnuli
