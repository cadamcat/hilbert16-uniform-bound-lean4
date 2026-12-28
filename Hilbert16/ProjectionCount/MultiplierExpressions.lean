import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.Barrier
import Hilbert16.ProjectionCount.ExpressionAnalytic
/-!
# Retained multiplier expressions

Coordinate derivatives commute with retention of the original coordinates.
The multiplier-gradient map and its equations for a fixed tilt are finite
differential and algebraic expressions on the original retained domain.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem Set
open scoped ContDiff BigOperators

variable {a n m : ℕ}

/-- The continuous linear map retaining the original coordinate block. -/
def originalLinearMap (_S : OpenSystem a n m) (extra : ℕ) :
    Space (a + n + extra) →L[ℝ] Space (a + n) :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.castAdd extra j)

@[simp] theorem originalLinearMap_apply (S : OpenSystem a n m) (extra : ℕ)
    (z : Space (a + n + extra)) : originalLinearMap S extra z = S.original extra z := rfl

theorem originalLinearMap_single (S : OpenSystem a n m) (extra : ℕ)
    (j : Fin (a + n)) :
    originalLinearMap S extra (Pi.single (Fin.castAdd extra j) 1) = Pi.single j 1 := by
  ext i
  change (Pi.single (Fin.castAdd extra j) 1 : Space (a + n + extra)) (Fin.castAdd extra i) =
    (Pi.single j 1 : Space (a + n)) i
  simp [Pi.single_apply]

/-- Differentiating a retained function in an original coordinate gives the
corresponding derivative on the original space. -/
theorem fderiv_original_apply_single (S : OpenSystem a n m) (extra : ℕ)
    (f : Space (a + n) → ℝ) (z : Space (a + n + extra))
    (hf : DifferentiableAt ℝ f (S.original extra z)) (j : Fin (a + n)) :
    fderiv ℝ (fun w => f (S.original extra w)) z (Pi.single (Fin.castAdd extra j) 1) =
      fderiv ℝ f (S.original extra z) (Pi.single j 1) := by
  have h := hf.hasFDerivAt.comp z (originalLinearMap S extra).hasFDerivAt
  have hd : fderiv ℝ (fun w => f (S.original extra w)) z =
      (fderiv ℝ f (S.original extra z)).comp (originalLinearMap S extra) := by
    simpa only [Function.comp_def, originalLinearMap_apply] using h.fderiv
  rw [hd, ContinuousLinearMap.comp_apply, originalLinearMap_single]

theorem equationExpression_derivative_eval (S : OpenSystem a n m) (extra : ℕ)
    (i : Fin m) (j : Fin (a + n)) {z : Space (a + n + extra)}
    (hz : S.original extra z ∈ S.domain) :
    (Expression.differentiate (Fin.castAdd extra j) (.equation i) : Expression S extra).eval z =
      fderiv ℝ (fun w => S.equation w i) (S.original extra z) (Pi.single j 1) := by
  exact fderiv_original_apply_single S extra _ z
    ((analyticAt_pi_iff.mp (S.equation_analytic _ hz) i).differentiableAt) j

theorem barrierExpression_derivative_eval (S : OpenSystem a n m) (extra : ℕ)
    (j : Fin (a + n)) {z : Space (a + n + extra)}
    (hz : S.original extra z ∈ S.domain) :
    (Expression.differentiate (Fin.castAdd extra j) (barrierExpression S extra)).eval z =
      fderiv ℝ (barrier S) (S.original extra z) (Pi.single j 1) := by
  change fderiv ℝ (barrierExpression S extra).eval z _ = _
  rw [barrierExpression_eval]
  exact fderiv_original_apply_single S extra _ z (barrier_analytic S _ hz).differentiableAt j

/-- One component of the multiplier-gradient map, with arbitrary multiplier indices. -/
def multiplierExpression (S : OpenSystem a n m) (extra : ℕ)
    (lamIndex : Fin m → Fin (a + n + extra)) (j : Fin (a + n)) : Expression S extra :=
  .add (sumExpression fun i : Fin m => .mul (.coordinate (lamIndex i))
    (.differentiate (Fin.castAdd extra j) (.equation i)))
    (.mul (.constant (-1)) (.differentiate (Fin.castAdd extra j) (barrierExpression S extra)))

theorem multiplierExpression_eval (S : OpenSystem a n m) (extra : ℕ)
    (lamIndex : Fin m → Fin (a + n + extra)) (j : Fin (a + n))
    {z : Space (a + n + extra)} (hz : S.original extra z ∈ S.domain) :
    (multiplierExpression S extra lamIndex j).eval z =
      (∑ i, z (lamIndex i) *
        fderiv ℝ (fun w => S.equation w i) (S.original extra z) (Pi.single j 1)) -
      fderiv ℝ (barrier S) (S.original extra z) (Pi.single j 1) := by
  change (sumExpression _).eval z + (-1) *
    (Expression.differentiate (Fin.castAdd extra j) (barrierExpression S extra)).eval z = _
  rw [sumExpression_eval]
  change (∑ i, z (lamIndex i) *
    (Expression.differentiate (Fin.castAdd extra j) (.equation i) : Expression S extra).eval z) +
    (-1) * (Expression.differentiate (Fin.castAdd extra j) (barrierExpression S extra)).eval z = _
  simp only [equationExpression_derivative_eval S extra, barrierExpression_derivative_eval S extra,
    hz, neg_one_mul, sub_eq_add_neg]

theorem multiplierExpression_regularAt (S : OpenSystem a n m) (extra : ℕ)
    (lamIndex : Fin m → Fin (a + n + extra)) (j : Fin (a + n))
    {z : Space (a + n + extra)} (hz : S.original extra z ∈ S.domain) :
    (multiplierExpression S extra lamIndex j).RegularAt z := by
  simp only [multiplierExpression, Expression.RegularAt, sumExpression_regularAt,
    true_and, and_self]
  exact ⟨fun _ => trivial, barrierExpression_regularAt S extra hz⟩

/-- The multiplier map in selected original coordinate directions. Multipliers
are appended after all original coordinates. -/
def multiplierMap (S : OpenSystem a n m) {k : ℕ} (directions : Fin k → Fin (a + n))
    (z : Space (a + n + m)) : Space k :=
  fun j => (multiplierExpression S m (Fin.natAdd (a + n)) (directions j)).eval z

theorem multiplierMap_apply (S : OpenSystem a n m) {k : ℕ}
    (directions : Fin k → Fin (a + n)) {z : Space (a + n + m)}
    (hz : S.original m z ∈ S.domain) (j : Fin k) :
    multiplierMap S directions z j =
      (∑ i, z (Fin.natAdd (a + n) i) *
        fderiv ℝ (fun w => S.equation w i) (S.original m z) (Pi.single (directions j) 1)) -
      fderiv ℝ (barrier S) (S.original m z) (Pi.single (directions j) 1) :=
  multiplierExpression_eval S m _ _ hz

theorem multiplierMap_analytic (S : OpenSystem a n m) {k : ℕ}
    (directions : Fin k → Fin (a + n)) :
    AnalyticOnNhd ℝ (multiplierMap S directions) ((S.original m) ⁻¹' S.domain) := by
  intro z hz
  exact AnalyticAt.pi fun j => expression_analyticAt _ hz
    (multiplierExpression_regularAt S m _ (directions j) hz)

theorem multiplierMap_contDiffOn (S : OpenSystem a n m) {k : ℕ}
    (directions : Fin k → Fin (a + n)) :
    ContDiffOn ℝ ∞ (multiplierMap S directions) ((S.original m) ⁻¹' S.domain) :=
  (multiplierMap_analytic S directions).contDiffOn_of_completeSpace

/-- Retained multiplier equations for a fixed tilt, before determinant restrictions. -/
def multiplierGenerated (S : OpenSystem a n m) {k : ℕ}
    (directions : Fin k → Fin (a + n)) (ell : Space k) : Generated S m where
  equations := List.ofFn fun j => .add
    (multiplierExpression S m (Fin.natAdd (a + n)) (directions j)) (.constant (-ell j))
  margins := []

theorem multiplierGenerated_domain (S : OpenSystem a n m) {k : ℕ}
    (directions : Fin k → Fin (a + n)) (ell : Space k) :
    (multiplierGenerated S directions ell).domain = (S.original m) ⁻¹' S.domain := by
  ext z
  constructor
  · exact fun hz => hz.1
  · intro hz
    refine ⟨hz, ?_, by simp [multiplierGenerated]⟩
    simp only [multiplierGenerated, List.forall_mem_ofFn_iff]
    intro j
    exact ⟨multiplierExpression_regularAt S m _ _ hz, trivial⟩

/-- The generated zero locus keeps the original zero equations and all original
restrictions, and imposes exactly the chosen multiplier-map value. -/
theorem multiplierGenerated_zeros (S : OpenSystem a n m) {k : ℕ}
    (directions : Fin k → Fin (a + n)) (ell : Space k) :
    (multiplierGenerated S directions ell).zeros =
      {z | S.original m z ∈ S.zeros ∧ multiplierMap S directions z = ell} := by
  ext z
  simp only [Generated.zeros, mem_ofPred_eq]
  rw [multiplierGenerated_domain]
  simp only [mem_preimage, zeros, mem_ofPred_eq, multiplierGenerated,
    List.forall_mem_ofFn_iff, Expression.eval]
  constructor
  · intro hz
    refine ⟨⟨hz.1, hz.2.1⟩, funext fun j => ?_⟩
    have hj := hz.2.2 j
    change multiplierMap S directions z j + -ell j = 0 at hj
    exact eq_of_sub_eq_zero hj
  · intro hz
    refine ⟨hz.1.1, hz.1.2, fun j => ?_⟩
    change multiplierMap S directions z j + -ell j = 0
    rw [hz.2]
    exact add_neg_cancel _

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.fderiv_original_apply_single
#print axioms Hilbert16.ProjectionCount.multiplierExpression_eval
#print axioms Hilbert16.ProjectionCount.multiplierMap_analytic
#print axioms Hilbert16.ProjectionCount.multiplierGenerated_domain
#print axioms Hilbert16.ProjectionCount.multiplierGenerated_zeros
