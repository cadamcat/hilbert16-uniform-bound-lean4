import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.Barrier
import Hilbert16.ProjectionCount.ExpressionAnalytic
import Hilbert16.ProjectionCount.ExpressionDeterminant
import Hilbert16.ProjectionCount.MultiplierExpressions
import Hilbert16.ProjectionCount.MultiplierRegularity
/-!
# Determinant restrictions for multiplier systems

The multiplier Jacobian determinant is a retained differential expression.
Its square defines a strict margin selecting precisely the regular multiplier
solutions. For generic tilts, this restriction keeps every solution on almost
every retained parameter slice.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem MeasureTheory
open scoped ContDiff

/-- The vector of retained multiplier equations followed by the original
equations, in the expression grammar. -/
def multiplierEquationExpressions {a n m k : ℕ} (S : OpenSystem a n m)
    (directions : Fin k → Fin (a + n)) (ell : Space k) :
    Fin (k + m) → Expression S m :=
  Fin.addCases (fun j => .add
    (multiplierExpression S m (Fin.natAdd (a + n)) (directions j)) (.constant (-ell j)))
    (fun i => .equation i)

theorem multiplierEquationExpressions_eval {a n m k : ℕ} (S : OpenSystem a n m)
    (directions : Fin k → Fin (a + n)) (ell : Space k)
    (z : Space (a + n + m)) (j : Fin (k + m)) :
    (multiplierEquationExpressions S directions ell j).eval z =
      multiplierEquationMap S directions ell z j := by
  refine Fin.addCases ?_ ?_ j <;> intro i <;>
    simp [multiplierEquationExpressions, multiplierEquationMap, multiplierMap,
      Expression.eval, sub_eq_add_neg]

theorem multiplierEquationExpressions_regularAt {a n m k : ℕ} (S : OpenSystem a n m)
    (directions : Fin k → Fin (a + n)) (ell : Space k)
    {z : Space (a + n + m)} (hz : S.original m z ∈ S.domain) (j : Fin (k + m)) :
    (multiplierEquationExpressions S directions ell j).RegularAt z := by
  refine Fin.addCases ?_ ?_ j
  · intro i
    simpa only [multiplierEquationExpressions, Fin.addCases_left, Expression.RegularAt,
      and_true] using multiplierExpression_regularAt S m (Fin.natAdd (a + n)) (directions i) hz
  · intro i
    simp [multiplierEquationExpressions, Expression.RegularAt]

/-- The constant derivative of the conventional unknown-coordinate slice. -/
def multiplierSliceDerivative (b r n m : ℕ) :
    Space ((r + n) + m) →L[ℝ] Space (((b + r) + n) + m) :=
  (retainedMultiplierCoordinates b r n m).toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Space b) (Space ((r + n) + m)))

theorem hasFDerivAt_retainedMultiplierSlice {b r n m : ℕ}
    (q : Space b) (y : Space ((r + n) + m)) :
    HasFDerivAt (fun v => retainedMultiplierCoordinates b r n m (q, v))
      (multiplierSliceDerivative b r n m) y :=
  (retainedMultiplierCoordinates b r n m).hasFDerivAt.comp y
    (hasFDerivAt_prodMk_right q y)

/-- The determinant of the square multiplier Jacobian in conventional
unknown coordinates, expressed on the full retained ambient space. -/
def multiplierDeterminantExpression {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) :
    Expression S m :=
  derivativeDeterminantExpression (multiplierEquationExpressions S directions ell)
    (multiplierSliceDerivative b r n m)

theorem multiplierDeterminantExpression_regularAt {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    {z : Space (((b + r) + n) + m)} (hz : S.original m z ∈ S.domain) :
    (multiplierDeterminantExpression S directions ell).RegularAt z :=
  derivativeDeterminantExpression_regularAt _ _ z
    (multiplierEquationExpressions_regularAt S directions ell hz)

theorem multiplierDeterminantExpression_analytic {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) :
    AnalyticOnNhd ℝ (multiplierDeterminantExpression S directions ell).eval
      ((S.original m) ⁻¹' S.domain) := by
  intro z hz
  exact expression_analyticAt _ hz (multiplierDeterminantExpression_regularAt S directions ell hz)

theorem multiplierDeterminantExpression_eval {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (q : Space b) (y : Space ((r + n) + m))
    (hy : S.original m (retainedMultiplierCoordinates b r n m (q, y)) ∈ S.domain) :
    (multiplierDeterminantExpression S directions ell).eval
        (retainedMultiplierCoordinates b r n m (q, y)) =
      LinearMap.det (fderiv ℝ (fun v => multiplierEquationMap S directions ell
        (retainedMultiplierCoordinates b r n m (q, v))) y).toLinearMap := by
  exact derivativeDeterminantExpression_eval (multiplierEquationExpressions S directions ell)
    (multiplierEquationMap S directions ell) (multiplierEquationExpressions_eval S directions ell)
    (fun v => retainedMultiplierCoordinates b r n m (q, v))
    (multiplierSliceDerivative b r n m) y
    (multiplierEquationMap_analytic S directions ell _ hy).differentiableAt
    (hasFDerivAt_retainedMultiplierSlice q y)

theorem multiplierDeterminantExpression_sq_pos_iff {b r n m : ℕ}
    (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (q : Space b) (y : Space ((r + n) + m))
    (hy : S.original m (retainedMultiplierCoordinates b r n m (q, y)) ∈ S.domain) :
    0 < ((multiplierDeterminantExpression S directions ell).eval
      (retainedMultiplierCoordinates b r n m (q, y))) ^ 2 ↔
      Function.Bijective (fderiv ℝ (fun v => multiplierEquationMap S directions ell
        (retainedMultiplierCoordinates b r n m (q, v))) y) := by
  rw [sq_pos_iff, multiplierDeterminantExpression_eval S directions ell q y hy]
  exact linearMap_det_ne_zero_iff_bijective _

/-- Retained multiplier equations with the square of their unknown Jacobian
determinant kept as a strict margin. -/
def regularMultiplierGenerated {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) : Generated S m where
  equations := (multiplierGenerated S directions ell).equations
  margins := [.mul (multiplierDeterminantExpression S directions ell)
    (multiplierDeterminantExpression S directions ell)]

theorem regularMultiplierGenerated_domain {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) :
    (regularMultiplierGenerated S directions ell).domain =
      {z | S.original m z ∈ S.domain ∧ (multiplierDeterminantExpression S directions ell).eval z ≠ 0} := by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1, ?_⟩
    have hpos : 0 < (multiplierDeterminantExpression S directions ell).eval z *
        (multiplierDeterminantExpression S directions ell).eval z :=
      (hz.2.2 (.mul (multiplierDeterminantExpression S directions ell)
        (multiplierDeterminantExpression S directions ell)) (by simp [regularMultiplierGenerated])).2
    exact sq_pos_iff.mp (by simpa only [pow_two] using hpos)
  · intro hz
    refine ⟨hz.1, ?_, ?_⟩
    · have h_old : z ∈ (multiplierGenerated S directions ell).domain := by
        rw [multiplierGenerated_domain]
        exact hz.1
      exact h_old.2.1
    · intro e he
      have heq : e = .mul (multiplierDeterminantExpression S directions ell)
          (multiplierDeterminantExpression S directions ell) := by
        simpa only [regularMultiplierGenerated, List.mem_singleton] using he
      subst e
      have hreg := multiplierDeterminantExpression_regularAt S directions ell hz.1
      refine ⟨⟨hreg, hreg⟩, ?_⟩
      simpa only [Expression.eval, ← pow_two] using sq_pos_iff.mpr hz.2

theorem regularMultiplierGenerated_zeros {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n)) :
    (regularMultiplierGenerated S directions ell).zeros =
      (multiplierGenerated S directions ell).zeros ∩
        {z | (multiplierDeterminantExpression S directions ell).eval z ≠ 0} := by
  ext z
  simp only [Generated.zeros, regularMultiplierGenerated_domain, multiplierGenerated_domain,
    Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  change ((S.original m z ∈ S.domain ∧
      (multiplierDeterminantExpression S directions ell).eval z ≠ 0) ∧
      S.equation (S.original m z) = 0 ∧
      ∀ e ∈ (multiplierGenerated S directions ell).equations, e.eval z = 0) ↔
    (S.original m z ∈ S.domain ∧ S.equation (S.original m z) = 0 ∧
      ∀ e ∈ (multiplierGenerated S directions ell).equations, e.eval z = 0) ∧
      (multiplierDeterminantExpression S directions ell).eval z ≠ 0
  tauto

/-- The determinant restriction selects exactly the generated zeros with
bijective unknown-coordinate derivative. -/
theorem regularMultiplierGenerated_zero_iff {b r n m : ℕ} (S : OpenSystem (b + r) n m)
    (directions : Fin (r + n) → Fin ((b + r) + n)) (ell : Space (r + n))
    (q : Space b) (y : Space ((r + n) + m)) :
    retainedMultiplierCoordinates b r n m (q, y) ∈ (regularMultiplierGenerated S directions ell).zeros ↔
      retainedMultiplierCoordinates b r n m (q, y) ∈ (multiplierGenerated S directions ell).zeros ∧
        Function.Bijective (fderiv ℝ (fun v => multiplierEquationMap S directions ell
          (retainedMultiplierCoordinates b r n m (q, v))) y) := by
  rw [regularMultiplierGenerated_zeros]
  constructor
  · intro hz
    exact ⟨hz.1, (multiplierDeterminantExpression_sq_pos_iff S directions ell q y hz.1.1.1).mp
      (sq_pos_iff.mpr hz.2)⟩
  · intro hz
    exact ⟨hz.1, sq_pos_iff.mp
      ((multiplierDeterminantExpression_sq_pos_iff S directions ell q y hz.1.1.1).mpr hz.2)⟩

/-- For almost every tilt and almost every retained parameter, the determinant
restriction retains every multiplier solution on that parameter slice. -/
theorem ae_regularMultiplierGenerated_slice_eq {b r n : ℕ}
    (S : OpenSystem (b + r) n n) (hreg : S.RowRegular)
    (directions : Fin (r + n) → Fin ((b + r) + n)) :
    ∀ᵐ ell : Space (r + n) ∂volume, ∀ᵐ q : Space b ∂volume,
      (fun y => retainedMultiplierCoordinates b r n n (q, y)) ⁻¹'
          (regularMultiplierGenerated S directions ell).zeros =
        (fun y => retainedMultiplierCoordinates b r n n (q, y)) ⁻¹'
          (multiplierGenerated S directions ell).zeros := by
  filter_upwards [ae_regular_retained_multiplier_systems S hreg directions] with ell hell
  filter_upwards [hell] with q hq
  ext y
  change retainedMultiplierCoordinates b r n n (q, y) ∈
      (regularMultiplierGenerated S directions ell).zeros ↔ _
  rw [regularMultiplierGenerated_zero_iff]
  exact ⟨And.left, fun hy => ⟨hy, hq y hy⟩⟩

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.multiplierDeterminantExpression_regularAt
#print axioms Hilbert16.ProjectionCount.multiplierDeterminantExpression_analytic
#print axioms Hilbert16.ProjectionCount.multiplierDeterminantExpression_eval
#print axioms Hilbert16.ProjectionCount.multiplierDeterminantExpression_sq_pos_iff
#print axioms Hilbert16.ProjectionCount.regularMultiplierGenerated_domain
#print axioms Hilbert16.ProjectionCount.regularMultiplierGenerated_zero_iff
#print axioms Hilbert16.ProjectionCount.ae_regularMultiplierGenerated_slice_eq
