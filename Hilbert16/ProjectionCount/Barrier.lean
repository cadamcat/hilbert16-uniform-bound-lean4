import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith
import Hilbert16.Blueprint.Systems
import Hilbert16.ProjectionCount.ExpressionAnalytic
/-!
# Coercive analytic barriers

The sum of coordinate squares and inverse margin squares is a retained
expression. Every linear tilt of this barrier has compact sublevels on the
original open domain, by positive-margin completeness.
-/

noncomputable section

namespace Hilbert16.ProjectionCount

open Hilbert16.Blueprint Hilbert16.Blueprint.OpenSystem
open Set Filter
open scoped BigOperators ContDiff Topology

variable {a n m extra : ℕ} {S : OpenSystem a n m}

/-- Finite sums expressed using only the original expression constructors. -/
def sumExpression : {k : ℕ} → (Fin k → Expression S extra) → Expression S extra
  | 0, _ => .constant 0
  | k + 1, f => .add (f 0) (sumExpression (fun j : Fin k => f j.succ))

@[simp] theorem sumExpression_eval {k : ℕ} (f : Fin k → Expression S extra)
    (z : Space (a + n + extra)) :
    (sumExpression f).eval z = ∑ j, (f j).eval z := by
  induction k with
  | zero => simp [sumExpression, Expression.eval]
  | succ k ih => simp [sumExpression, Expression.eval, Fin.sum_univ_succ, ih]

@[simp] theorem sumExpression_regularAt {k : ℕ} (f : Fin k → Expression S extra)
    (z : Space (a + n + extra)) :
    (sumExpression f).RegularAt z ↔ ∀ j, (f j).RegularAt z := by
  induction k with
  | zero => simp [sumExpression, Expression.RegularAt]
  | succ k ih => simp [sumExpression, Expression.RegularAt, Fin.forall_fin_succ, ih]

/-- The barrier on all original coordinates, including parameters. -/
def barrier (S : OpenSystem a n m) (z : Space (a + n)) : ℝ :=
  1 + (∑ j, (z j) ^ 2) + ∑ j, ((S.margin j z)⁻¹) ^ 2

/-- The same barrier, with additional coordinates retained as free variables. -/
def barrierExpression (S : OpenSystem a n m) (extra : ℕ) : Expression S extra :=
  .add (.add (.constant 1) (sumExpression fun j : Fin (a + n) =>
    .mul (.coordinate (Fin.castAdd extra j)) (.coordinate (Fin.castAdd extra j))))
    (sumExpression fun j : Fin S.marginCount => .mul (.inv (.margin j)) (.inv (.margin j)))

theorem barrierExpression_eval (S : OpenSystem a n m) (extra : ℕ) :
    (barrierExpression S extra).eval = fun z => barrier S (S.original extra z) := by
  funext z
  simp [barrierExpression, Expression.eval, barrier, original, pow_two]

theorem barrierExpression_regularAt (S : OpenSystem a n m) (extra : ℕ)
    {z : Space (a + n + extra)} (hz : S.original extra z ∈ S.domain) :
    (barrierExpression S extra).RegularAt z := by
  simp only [barrierExpression, Expression.RegularAt, sumExpression_regularAt,
    Expression.eval, true_and, and_self]
  exact ⟨fun _ => trivial, fun j => ne_of_gt (S.margin_positive _ hz j)⟩

theorem barrier_analytic (S : OpenSystem a n m) : AnalyticOnNhd ℝ (barrier S) S.domain := by
  intro z hz
  have horiginal (w : Space (a + n)) : S.original 0 w = w := by
    funext j
    change w (Fin.castAdd 0 j) = w j
    congr 1
  have h := expression_analyticAt (barrierExpression S 0)
    (z := z) (by rwa [horiginal])
    (barrierExpression_regularAt S 0 (by rwa [horiginal]))
  have heq : (barrierExpression S 0).eval = barrier S := by
    rw [barrierExpression_eval]
    funext w
    rw [horiginal]
  rwa [heq] at h

/-- An arbitrary fixed linear tilt, allowing zero coefficients on fixed coordinates. -/
def tiltedBarrier (S : OpenSystem a n m) (ell z : Space (a + n)) : ℝ :=
  barrier S z + ∑ j, ell j * z j

theorem tiltedBarrier_analytic (S : OpenSystem a n m) (ell : Space (a + n)) :
    AnalyticOnNhd ℝ (tiltedBarrier S ell) S.domain := by
  intro z hz
  apply (barrier_analytic S z hz).add
  exact Finset.analyticAt_fun_sum _ fun j _ =>
    analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℝ) j).analyticAt z)

theorem one_le_barrier (S : OpenSystem a n m) (z : Space (a + n)) :
    1 ≤ barrier S z := by
  have hc := Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (z j))
  have hm := Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg ((S.margin j z)⁻¹))
  unfold barrier
  linarith

theorem coordinate_sq_le_barrier (S : OpenSystem a n m) (z : Space (a + n))
    (j : Fin (a + n)) : (z j) ^ 2 ≤ barrier S z := by
  have hle := Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => sq_nonneg (z i))
    (Finset.mem_univ j)
  have hm := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg ((S.margin i z)⁻¹))
  unfold barrier
  linarith

theorem margin_inv_sq_le_barrier (S : OpenSystem a n m) (z : Space (a + n))
    (j : Fin S.marginCount) : ((S.margin j z)⁻¹) ^ 2 ≤ barrier S z := by
  have hle := Finset.single_le_sum
    (fun i (_ : i ∈ Finset.univ) => sq_nonneg ((S.margin i z)⁻¹)) (Finset.mem_univ j)
  have hc := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg (z i))
  unfold barrier
  linarith

/-- Completing the square controls the original barrier after any linear tilt. -/
theorem barrier_le_twice_tilted (S : OpenSystem a n m) (ell z : Space (a + n)) :
    barrier S z ≤ 2 * tiltedBarrier S ell z + ∑ j, (ell j) ^ 2 := by
  have hq : 0 ≤ ∑ j, ((z j) ^ 2 + 2 * (ell j * z j) + (ell j) ^ 2) := by
    apply Finset.sum_nonneg
    intro j _
    nlinarith [sq_nonneg (z j + ell j)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hq
  have hm := Finset.sum_nonneg (s := Finset.univ) (fun i _ => sq_nonneg ((S.margin i z)⁻¹))
  unfold tiltedBarrier barrier
  linarith

/-- A barrier bound controls both the ambient norm and every positive margin. -/
theorem barrier_sublevel_bounds (S : OpenSystem a n m) {z : Space (a + n)}
    (hz : z ∈ S.domain) {C : ℝ} (hC : 0 ≤ C) (h : barrier S z ≤ C) :
    ‖z‖ ≤ C + 1 ∧ ∀ j, (C + 1)⁻¹ ≤ S.margin j z := by
  constructor
  · apply (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ C + 1)).2
    intro j
    have hj := (coordinate_sq_le_barrier S z j).trans h
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [sq_nonneg (z j - 1), sq_nonneg (z j + 1)]
  · intro j
    apply (inv_le_comm₀ (by linarith : 0 < C + 1) (S.margin_positive z hz j)).2
    have hj := (margin_inv_sq_le_barrier S z j).trans h
    nlinarith [sq_nonneg ((S.margin j z)⁻¹ - 1)]

/-- Positive-margin completeness closes every tilted sublevel inside the domain. -/
theorem tiltedBarrier_sublevel_isCompact (S : OpenSystem a n m)
    (ell : Space (a + n)) (R : ℝ) :
    IsCompact {z | z ∈ S.domain ∧ tiltedBarrier S ell z ≤ R} := by
  let C : ℝ := max (2 * R + ∑ j, (ell j) ^ 2) 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound (z : Space (a + n)) (hz : tiltedBarrier S ell z ≤ R) : barrier S z ≤ C :=
    (barrier_le_twice_tilted S ell z).trans
      ((by linarith : 2 * tiltedBarrier S ell z + ∑ j, (ell j) ^ 2 ≤
        2 * R + ∑ j, (ell j) ^ 2).trans (le_max_left _ _))
  have hclosed : IsClosed {z | z ∈ S.domain ∧ tiltedBarrier S ell z ≤ R} := by
    apply IsSeqClosed.isClosed
    intro z b hz hzb
    have hb : b ∈ S.domain := S.positive_margin_complete z b (fun k => (hz k).1) hzb
      (fun j => ⟨(C + 1)⁻¹, inv_pos.mpr (by linarith),
        fun k => (barrier_sublevel_bounds S (hz k).1 hC (hbound _ (hz k).2)).2 j⟩)
    exact ⟨hb, le_of_tendsto ((tiltedBarrier_analytic S ell b hb).continuousAt.tendsto.comp hzb)
      (Eventually.of_forall fun k => (hz k).2)⟩
  apply Metric.isCompact_of_isClosed_isBounded hclosed
  apply (Metric.isBounded_closedBall (x := (0 : Space (a + n))) (r := C + 1)).subset
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (barrier_sublevel_bounds S hz.1 hC (hbound z hz.2)).1

end Hilbert16.ProjectionCount

#print axioms Hilbert16.ProjectionCount.barrierExpression_regularAt
#print axioms Hilbert16.ProjectionCount.barrier_analytic
#print axioms Hilbert16.ProjectionCount.barrier_le_twice_tilted
#print axioms Hilbert16.ProjectionCount.barrier_sublevel_bounds
#print axioms Hilbert16.ProjectionCount.tiltedBarrier_sublevel_isCompact
