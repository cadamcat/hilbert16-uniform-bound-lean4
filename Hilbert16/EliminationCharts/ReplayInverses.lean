import Hilbert16.Blueprint.Elimination.FiniteFormulas.ReplayBasis
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.Elimination.TaylorAtoms.TransverseCenter
import Hilbert16.Blueprint.Systems
import Hilbert16.EliminationCharts.GeneratorSegments
import Hilbert16.EliminationNumerics.Basic
/-!
# Relative inverse corrections in finite replay

A fixed reverse Taylor formula retains the positive moderate lower bound
of its actual center generator. The two inverse factors cost twice the
moderation power; one additional power ensures positivity uniformly.
-/

noncomputable section

namespace Hilbert16.EliminationCharts

open Set Filter
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A relative error below half a positive lower bound controls the actual
reciprocal, including at points where the error vanishes.
Source: `05-elimination.tex:295–305`. -/
theorem inverse_error_of_lower_bound {a b m ε : ℝ} (hm : 0 < m)
    (ha : m ≤ a) (he : |b - a| ≤ ε) (hsmall : ε ≤ m / 2) :
    a / 2 ≤ b ∧ b ≤ 3 * a / 2 ∧ 0 < b ∧
      b⁻¹ ≤ 2 / m ∧ |b⁻¹ - a⁻¹| ≤ 2 * ε / m ^ 2 := by
  have ha0 : 0 < a := hm.trans_le ha
  have hε : 0 ≤ ε := (abs_nonneg _).trans he
  have he' := abs_le.mp he
  have hhalf : a / 2 ≤ b := by linarith
  have hupper : b ≤ 3 * a / 2 := by linarith
  have hb : 0 < b := lt_of_lt_of_le (by positivity : 0 < a / 2) hhalf
  have hbm : m / 2 ≤ b := (div_le_div_of_nonneg_right ha (by norm_num)).trans hhalf
  have hinv : b⁻¹ ≤ 2 / m := by
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ hb hm).2
    linarith
  refine ⟨hhalf, hupper, hb, hinv, ?_⟩
  have hdenom : m ^ 2 / 2 ≤ b * a := by
    have h := mul_le_mul hbm ha hm.le (by positivity : 0 ≤ b)
    nlinarith
  have hid : b⁻¹ - a⁻¹ = (a - b) / (b * a) := by
    field_simp
  rw [hid, abs_div, abs_of_pos (mul_pos hb ha0), abs_sub_comm]
  calc
    |b - a| / (b * a) ≤ ε / (b * a) := by gcongr
    _ ≤ ε / (m ^ 2 / 2) :=
      div_le_div_of_nonneg_left hε (by positivity) hdenom
    _ = 2 * ε / m ^ 2 := by ring

variable {D : ℕ} {r : NumericalWidth}

/-- Denominator losses are fixed before accuracy and Taylor depth. At that
fixed depth, an actual reverse Taylor error with one spare power gives a
positive unit, a moderate reciprocal, and the requested inverse accuracy.
Source: `05-elimination.tex:284–312`. -/
theorem generator_reverseTaylor_inverse (B : ReplayBasis D r)
    (i : Fin B.generatorCount) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ ∀ (T J : ℕ) (E : ℝ), 0 ≤ E →
      (∀ᶠ q in atTop, ∀ x ∈ B.region q,
        |reverseTaylor B.slot J (B.generator i q) x -
          B.generator i q (transverseCenter B.slot x)| ≤
            E * r.value q ^ (T + 2 * N + 1)) →
      ∀ᶠ q in atTop, ∀ x ∈ B.region q,
        1 / 2 ≤ reverseTaylor B.slot J (B.generator i q) x /
          B.generator i q (transverseCenter B.slot x) ∧
        reverseTaylor B.slot J (B.generator i q) x /
          B.generator i q (transverseCenter B.slot x) ≤ 3 / 2 ∧
        0 < reverseTaylor B.slot J (B.generator i q) x ∧
        (reverseTaylor B.slot J (B.generator i q) x)⁻¹ ≤
          2 * C / r.value q ^ N ∧
        |(reverseTaylor B.slot J (B.generator i q) x)⁻¹ -
          (B.generator i q (transverseCenter B.slot x))⁻¹| ≤
            2 * C ^ 2 * E * r.value q ^ T := by
  obtain ⟨C, N, hC, hmoderate⟩ := generator_center_moderate B i
  refine ⟨C, N, hC, ?_⟩
  intro T J E hE herr
  have hsmall : ∀ᶠ q in atTop,
      C * E * r.value q ^ (T + N + 1) ≤ 1 / 2 := by
    simpa only [pow_zero, one_mul] using
      EliminationNumerics.eventually_logLoss_mul_pow_le
        r.tends_zero r.positive 0 (T + N + 1) (by omega) (C * E) (1 / 2) (by norm_num)
  have hleone : ∀ᶠ q in atTop, r.value q ≤ 1 := by
    exact (r.tends_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono
      fun q hq => hq.le
  filter_upwards [hmoderate, herr, hsmall, hleone] with q hq he hs h1 x hx
  have hr : 0 < r.value q := r.positive q
  let m : ℝ := r.value q ^ N / C
  let ε : ℝ := E * r.value q ^ (T + 2 * N + 1)
  have hm : 0 < m := by dsimp [m]; positivity
  have hε : ε ≤ m / 2 := by
    dsimp [m]
    rw [div_div]
    apply (le_div_iff₀ (mul_pos hC (by norm_num : (0 : ℝ) < 2))).2
    calc
      ε * (C * 2) = 2 * (C * E * r.value q ^ (T + N + 1)) * r.value q ^ N := by
        dsimp [ε]
        rw [show T + 2 * N + 1 = (T + N + 1) + N by omega, pow_add]
        ring
      _ ≤ 2 * (1 / 2) * r.value q ^ N := by gcongr
      _ = r.value q ^ N := by ring
  obtain ⟨hlower, hupper, hb, hinv, herror⟩ :=
    inverse_error_of_lower_bound hm (hq x hx).1 (he x hx) hε
  have ha : 0 < B.generator i q (transverseCenter B.slot x) :=
    hm.trans_le (hq x hx).1
  refine ⟨(le_div_iff₀ ha).2 (by linarith),
    (div_le_iff₀ ha).2 (by linarith), hb, ?_, ?_⟩
  · calc
      _ ≤ 2 / m := hinv
      _ = 2 * C / r.value q ^ N := by dsimp [m]; rw [div_div_eq_mul_div]
  · calc
      _ ≤ 2 * ε / m ^ 2 := herror
      _ = (2 * C ^ 2 * E * r.value q ^ T) * r.value q := by
        dsimp [ε, m]
        rw [show T + 2 * N + 1 = T + (N + N) + 1 by omega,
          pow_succ, pow_add, pow_add]
        field_simp
      _ ≤ 2 * C ^ 2 * E * r.value q ^ T := by
        exact mul_le_of_le_one_right (by positivity) h1

#print axioms inverse_error_of_lower_bound
#print axioms generator_reverseTaylor_inverse

end Hilbert16.EliminationCharts
