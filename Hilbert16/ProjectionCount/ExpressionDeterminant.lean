import Mathlib.LinearAlgebra.Determinant
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.Barrier
import Hilbert16.ProjectionCount.ExpressionAnalytic
/-!
# Determinants of differential expressions

Constant directional derivatives and determinants of finite expression matrices
belong to the differential and algebraic expression grammar. Evaluating the
result along an affine coordinate slice gives its ordinary Jacobian determinant.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem
open scoped BigOperators

variable {a n m extra : ℕ} {S : OpenSystem a n m}

/-- Finite products in the expression grammar. -/
def prodExpression : {k : ℕ} → (Fin k → Expression S extra) → Expression S extra
  | 0, _ => .constant 1
  | k + 1, f => .mul (f 0) (prodExpression (fun j : Fin k => f j.succ))

@[simp] theorem prodExpression_eval {k : ℕ} (f : Fin k → Expression S extra)
    (z : Space (a + n + extra)) :
    (prodExpression f).eval z = ∏ j, (f j).eval z := by
  induction k with
  | zero => simp [prodExpression, Expression.eval]
  | succ k ih => simp [prodExpression, Expression.eval, Fin.prod_univ_succ, ih]

@[simp] theorem prodExpression_regularAt {k : ℕ} (f : Fin k → Expression S extra)
    (z : Space (a + n + extra)) :
    (prodExpression f).RegularAt z ↔ ∀ j, (f j).RegularAt z := by
  induction k with
  | zero => simp [prodExpression, Expression.RegularAt]
  | succ k ih => simp [prodExpression, Expression.RegularAt, Fin.forall_fin_succ, ih]

/-- Express a sum over any finite type using a finite coordinate enumeration. -/
def finiteSumExpression {ι : Type*} [Fintype ι] (f : ι → Expression S extra) :
    Expression S extra :=
  sumExpression (fun j => f ((Fintype.equivFin ι).symm j))

@[simp] theorem finiteSumExpression_eval {ι : Type*} [Fintype ι]
    (f : ι → Expression S extra) (z : Space (a + n + extra)) :
    (finiteSumExpression f).eval z = ∑ j, (f j).eval z := by
  rw [finiteSumExpression, sumExpression_eval]
  exact Equiv.sum_comp (Fintype.equivFin ι).symm (fun j => (f j).eval z)

@[simp] theorem finiteSumExpression_regularAt {ι : Type*} [Fintype ι]
    (f : ι → Expression S extra) (z : Space (a + n + extra)) :
    (finiteSumExpression f).RegularAt z ↔ ∀ j, (f j).RegularAt z := by
  rw [finiteSumExpression, sumExpression_regularAt]
  constructor
  · intro h j
    simpa only [Equiv.symm_apply_apply] using h ((Fintype.equivFin ι) j)
  · intro h j
    exact h _

/-- The Leibniz formula as a finite differential and algebraic expression. -/
def determinantExpression {d : ℕ} (M : Fin d → Fin d → Expression S extra) :
    Expression S extra :=
  finiteSumExpression fun σ : Equiv.Perm (Fin d) =>
    .mul (.constant ((Equiv.Perm.sign σ : ℤ) : ℝ))
      (prodExpression fun j => M (σ j) j)

theorem determinantExpression_eval {d : ℕ} (M : Fin d → Fin d → Expression S extra)
    (z : Space (a + n + extra)) :
    (determinantExpression M).eval z = Matrix.det (fun i j => (M i j).eval z) := by
  rw [determinantExpression, finiteSumExpression_eval]
  simpa only [Expression.eval, prodExpression_eval] using
    (Matrix.det_apply' (fun i j => (M i j).eval z)).symm

theorem determinantExpression_regularAt {d : ℕ} (M : Fin d → Fin d → Expression S extra)
    (z : Space (a + n + extra)) (hM : ∀ i j, (M i j).RegularAt z) :
    (determinantExpression M).RegularAt z := by
  simp only [determinantExpression, finiteSumExpression_regularAt, Expression.RegularAt,
    true_and, prodExpression_regularAt]
  exact fun σ j => hM (σ j) j

/-- A constant directional derivative is a finite linear combination of
independent-coordinate derivatives. -/
def directionalDerivativeExpression (v : Space (a + n + extra))
    (f : Expression S extra) : Expression S extra :=
  sumExpression fun j => .mul (.constant (v j)) (.differentiate j f)

theorem directionalDerivativeExpression_eval (v : Space (a + n + extra))
    (f : Expression S extra) (z : Space (a + n + extra)) :
    (directionalDerivativeExpression v f).eval z = fderiv ℝ f.eval z v := by
  have hv : (∑ j, v j • (Pi.single j 1 : Space (a + n + extra))) = v := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using Finset.univ_sum_single v
  simp only [directionalDerivativeExpression, sumExpression_eval, Expression.eval]
  conv_rhs => rw [← hv, map_sum]
  simp only [map_smul, smul_eq_mul]

theorem directionalDerivativeExpression_regularAt (v : Space (a + n + extra))
    (f : Expression S extra) (z : Space (a + n + extra)) (hf : f.RegularAt z) :
    (directionalDerivativeExpression v f).RegularAt z := by
  simp only [directionalDerivativeExpression, sumExpression_regularAt,
    Expression.RegularAt, true_and]
  exact fun _ => hf

/-- The determinant of the derivative in the directions given by a fixed
linear slice map. -/
def derivativeDeterminantExpression {d : ℕ} (f : Fin d → Expression S extra)
    (C : Space d →L[ℝ] Space (a + n + extra)) : Expression S extra :=
  determinantExpression fun i j => directionalDerivativeExpression (C (Pi.single j 1)) (f i)

theorem derivativeDeterminantExpression_regularAt {d : ℕ}
    (f : Fin d → Expression S extra) (C : Space d →L[ℝ] Space (a + n + extra))
    (z : Space (a + n + extra)) (hf : ∀ i, (f i).RegularAt z) :
    (derivativeDeterminantExpression f C).RegularAt z :=
  determinantExpression_regularAt _ z fun i _ =>
    directionalDerivativeExpression_regularAt _ _ z (hf i)

/-- On a differentiable coordinate slice, the expression evaluates to the
determinant of the slice derivative. -/
theorem derivativeDeterminantExpression_eval {d : ℕ}
    (f : Fin d → Expression S extra) (F : Space (a + n + extra) → Space d)
    (heval : ∀ z i, (f i).eval z = F z i)
    (φ : Space d → Space (a + n + extra))
    (C : Space d →L[ℝ] Space (a + n + extra)) (y : Space d)
    (hF : DifferentiableAt ℝ F (φ y)) (hφ : HasFDerivAt φ C y) :
    (derivativeDeterminantExpression f C).eval (φ y) =
      LinearMap.det (fderiv ℝ (F ∘ φ) y).toLinearMap := by
  have hcomp := hF.hasFDerivAt.comp y hφ
  have hmatrix : (fun i j => fderiv ℝ (f i).eval (φ y) (C (Pi.single j 1))) =
      LinearMap.toMatrix' (fderiv ℝ (F ∘ φ) y).toLinearMap := by
    ext i j
    have hfun : (f i).eval = (ContinuousLinearMap.proj (R := ℝ) i) ∘ F :=
      funext fun z => heval z i
    have hscalar := (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp (φ y)
      hF.hasFDerivAt
    rw [hfun, hscalar.fderiv, LinearMap.toMatrix'_apply, hcomp.fderiv]
    rfl
  simp only [derivativeDeterminantExpression, determinantExpression_eval,
    directionalDerivativeExpression_eval]
  rw [hmatrix, LinearMap.det_toMatrix']

/-- A real square linear map has nonzero determinant exactly when it is bijective. -/
theorem linearMap_det_ne_zero_iff_bijective {d : ℕ} (A : Space d →L[ℝ] Space d) :
    LinearMap.det A.toLinearMap ≠ 0 ↔ Function.Bijective A := by
  constructor
  · intro hdet
    have hker : LinearMap.ker A.toLinearMap = ⊥ := by
      by_contra h
      exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h)
    have hinj : Function.Injective A := LinearMap.ker_eq_bot.mp hker
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  · intro hbij hdet
    exact (LinearMap.det_eq_zero_iff_ker_ne_bot.mp hdet) (LinearMap.ker_eq_bot.mpr hbij.1)

/-- Positivity of the square of the determinant expression detects exactly
the regular points of the square equation map on the slice. -/
theorem derivativeDeterminantExpression_sq_pos_iff {d : ℕ}
    (f : Fin d → Expression S extra) (F : Space (a + n + extra) → Space d)
    (heval : ∀ z i, (f i).eval z = F z i)
    (φ : Space d → Space (a + n + extra))
    (C : Space d →L[ℝ] Space (a + n + extra)) (y : Space d)
    (hF : DifferentiableAt ℝ F (φ y)) (hφ : HasFDerivAt φ C y) :
    0 < ((derivativeDeterminantExpression f C).eval (φ y)) ^ 2 ↔
      Function.Bijective (fderiv ℝ (F ∘ φ) y) := by
  rw [sq_pos_iff, derivativeDeterminantExpression_eval f F heval φ C y hF hφ]
  exact linearMap_det_ne_zero_iff_bijective _

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.determinantExpression_eval
#print axioms Hilbert16.ProjectionCount.directionalDerivativeExpression_eval
#print axioms Hilbert16.ProjectionCount.derivativeDeterminantExpression_regularAt
#print axioms Hilbert16.ProjectionCount.derivativeDeterminantExpression_eval
#print axioms Hilbert16.ProjectionCount.derivativeDeterminantExpression_sq_pos_iff
