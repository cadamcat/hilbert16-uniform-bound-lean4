import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.InverseMatrixFormula
/-! # The limiting matrix of a uniformly regular coordinate map

If the actual first derivative matrices have a common lower norm
bound, their entrywise limit is nonsingular. Thus an analytic
inverse-entry formula is admitted at the same ordinary limiting
point as the regular coordinate calculation.
Source: `05-elimination.tex:184–201,334–352`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology Matrix

variable {r : ℕ}

/-- Read a linear derivative as the matrix of its independent
coordinate columns. -/
theorem matrix_mulVec_of_linear (f : Space r →L[ℝ] Space r) (v : Space r) :
    (fun i j => f (Pi.single j 1) i : Matrix (Fin r) (Fin r) ℝ) *ᵥ v = f v := by
  have expansion : (∑ j, v j • (Pi.single j 1 : Space r)) = v := by
    classical
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  funext i
  calc
    _ = ∑ j, f (v j • (Pi.single j 1 : Space r)) i := by
      simp only [Matrix.mulVec, dotProduct, map_smul, Pi.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = f (∑ j, v j • (Pi.single j 1 : Space r)) i := by rw [map_sum,Finset.sum_apply]
    _ = f v i := by rw [expansion]

/-- A common lower derivative bound survives entrywise convergence,
so the limiting determinant cannot vanish. -/
theorem determinant_limit_ne_zero {M : Matrix (Fin r) (Fin r) ℝ}
    (A : ℕ → Matrix (Fin r) (Fin r) ℝ)
    (lim : ∀ i j, Tendsto (fun a => A a i j) atTop (𝓝 (M i j)))
    (K : ℝ) (bound : ∀ᶠ a in atTop, ∀ v : Space r, ‖v‖ ≤ K * ‖A a *ᵥ v‖) : M.det ≠ 0 := by
  intro zero
  obtain ⟨v,nonzero,eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr zero
  have conv : Tendsto (fun a => A a *ᵥ v) atTop (𝓝 (M *ᵥ v)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact tendsto_finset_sum Finset.univ fun j _ => (lim i j).mul_const (v j)
  have normLim := conv.norm
  rw [eq,norm_zero] at normLim
  have cost := normLim.const_mul K
  rw [mul_zero] at cost
  have lower : ∀ᶠ a in atTop, ‖v‖ ≤ K * ‖A a *ᵥ v‖ := bound.mono fun _ h => h v
  have small : ‖v‖ ≤ 0 := ge_of_tendsto cost lower
  exact nonzero (norm_le_zero_iff.mp small)

/-- The selected inverse norm bound implies a lower bound for all
columns in the maximum norm, and hence for the limiting matrix. -/
theorem determinant_limit_of_inverse_bound (f : ℕ → Space r →L[ℝ] Space r)
    {M : Matrix (Fin r) (Fin r) ℝ}
    (lim : ∀ i j, Tendsto (fun a => f a (Pi.single j 1) i) atTop (𝓝 (M i j)))
    (K : ℝ) (bound : ∀ᶠ a in atTop, (f a).IsInvertible ∧ ‖(f a).inverse‖ ≤ K) : M.det ≠ 0 := by
  apply determinant_limit_ne_zero (fun a i j => f a (Pi.single j 1) i) lim K
  filter_upwards [bound] with a ha v
  rw [matrix_mulVec_of_linear]
  have paid := (f a).inverse.le_opNorm (f a v)
  have eq : (f a).inverse (f a v) = v := ha.1.inverse_apply_self v
  rw [eq] at paid
  exact paid.trans (mul_le_mul_of_nonneg_right ha.2 (norm_nonneg _))

#print axioms matrix_mulVec_of_linear
#print axioms determinant_limit_ne_zero
#print axioms determinant_limit_of_inverse_bound

end Hilbert16.CleanRoom
