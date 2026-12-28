import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Separation.BackwardWindows
import Hilbert16.Separation.Pending.GoodSlopeOfPhase
/-! # Rate and cost stability on the horizontal projection

The derivative of the reciprocal speed is bounded by the angular
error. On a short interval this controls the variation of the
reference logarithm and then of the join cost in both directions.
Source: `02-flags.tex:305–336,581–634`, `03-separation.tex:959–1058`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation
open private rate_differentiable from Hilbert16.Separation.Pending.GoodSlopeOfPhase

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {G : AngularGeometry P} {j : Fin m} {u t r : ℝ}

theorem fringeVariation {f d : ℝ → ℝ} {M : ℝ} (pos : 0 < r)
    (diff : ∀ v, |v - u| ≤ r → HasDerivAt f (d v) v)
    (bound : ∀ v, |v - u| ≤ r → |d v| ≤ M) (near : |t - u| ≤ r) :
    |f t - f u| ≤ M * |t - u| := by
  let I := Metric.closedBall u r
  have inside (v) : v ∈ I ↔ |v - u| ≤ r := by unfold I; rw [Metric.mem_closedBall, Real.dist_eq]
  have estimate := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := d)
    (fun v hv => (diff v ((inside v).mp hv)).hasDerivWithinAt)
    (fun v hv => by rw [Real.norm_eq_abs]; exact bound v ((inside v).mp hv))
    (convex_closedBall u r) (Metric.mem_closedBall_self pos.le) ((inside t).mpr near)
  simpa only [Real.norm_eq_abs] using estimate

structure FringeInterval (G : AngularGeometry P) (j : Fin m) (u r : ℝ) : Prop where
  positive : 0 < r
  small : r * P.rate j u ≤ 1 / 16
  past : ∀ v, |v - u| ≤ r → G.commonStart < v
  accurate : ∀ v, |v - u| ≤ r → G.error.value v ≤ 1

namespace FringeInterval

theorem rate (h : FringeInterval G j u r) (near : |t - u| ≤ r) :
    3 / 4 * P.rate j u ≤ P.rate j t ∧ P.rate j t ≤ 5 / 4 * P.rate j u := by
  have start (v) (hv : |v - u| ≤ r) : (G.room true j).start < v := by rw [G.common_start]; exact h.past v hv
  have pos (v) (hv : |v - u| ≤ r) := G.rates_positive true j v (start v hv)
  have changeInv := fringeVariation (f := fun v => (P.rate j v)⁻¹)
    (d := fun v => -deriv (P.rate j) v / P.rate j v ^ 2) (M := 1) h.positive
    (fun v hv => (rate_differentiable P j v).hasDerivAt.inv (pos _ hv).ne') (by
      intro v hv
      have positive := pos v hv
      rw [abs_div, abs_neg, abs_of_pos (sq_pos_of_pos positive), div_le_iff₀ (sq_pos_of_pos positive)]
      exact (G.second_rate_small true j j v (start v hv)).trans
        (mul_le_mul_of_nonneg_right (h.accurate v hv) (sq_nonneg _))) near
  have p := pos u (by simpa using h.positive.le)
  have q := pos t near
  have inv : |(P.rate j t)⁻¹ - (P.rate j u)⁻¹| ≤ r := by linarith
  have estimate := mul_le_mul_of_nonneg_right inv (mul_pos p q).le
  rw [← abs_of_pos (mul_pos p q), ← abs_mul, abs_of_pos (mul_pos p q),
    show ((P.rate j t)⁻¹ - (P.rate j u)⁻¹) * (P.rate j u * P.rate j t) =
      P.rate j u - P.rate j t by field_simp] at estimate
  have bound := mul_le_mul_of_nonneg_right h.small q.le
  constructor <;> linarith [(abs_le.mp estimate).1, (abs_le.mp estimate).2]

theorem reference (h : FringeInterval G j u r) (near : |t - u| ≤ r) :
    |P.referenceLog j t - P.referenceLog j u| ≤ 1 / 8 := by
  have pos := G.rates_positive true j u (by rw [G.common_start]; exact h.past _ (by simpa using h.positive.le))
  have variation := fringeVariation h.positive (fun v _ => hasDerivAt_referenceLog P j v)
    (M := 5 / 4 * P.rate j u) (fun v hv => by
      obtain ⟨le, high⟩ := h.rate hv
      rw [abs_of_pos (by linarith : 0 < P.rate j v)]
      exact high) near
  linarith [mul_le_mul_of_nonneg_left near pos.le, h.small]

theorem cost (h : FringeInterval G j u r) (near : |t - u| ≤ r) :
    P.joinCost j u / 2 ≤ P.joinCost j t ∧ P.joinCost j t ≤ 2 * P.joinCost j u := by
  have p := G.rates_positive true j u (by rw [G.common_start]; exact h.past _ (by simpa using h.positive.le))
  have q := G.rates_positive true j t (by rw [G.common_start]; exact h.past _ near)
  obtain ⟨first, last⟩ := abs_le.mp (h.reference near)
  have le (x y : ℝ) (low : -(1 / 8) ≤ x - y) : 7 / 8 * Real.exp y ≤ Real.exp x := by
    have e : 7 / 8 ≤ Real.exp (x - y) := by linarith [Real.add_one_le_exp (x - y)]
    rwa [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at e
  obtain ⟨lower, upper⟩ := h.rate near
  unfold FreePath.joinCost FreePath.scale
  constructor
  · rw [div_div, div_le_div_iff₀ (by positivity) q]
    nlinarith [mul_le_mul_of_nonneg_left upper (Real.exp_pos (P.referenceLog j u)).le,
      mul_le_mul_of_nonneg_right (le _ _ first) p.le, mul_pos (Real.exp_pos (P.referenceLog j u)) p]
  rw [← mul_div_assoc, div_le_div_iff₀ q p]
  nlinarith [mul_le_mul_of_nonneg_right (le (P.referenceLog j u) (P.referenceLog j t) (by linarith)) q.le,
    mul_le_mul_of_nonneg_left lower (Real.exp_pos (P.referenceLog j t)).le, mul_pos (Real.exp_pos (P.referenceLog j t)) p]

#print axioms rate
#print axioms reference
#print axioms cost

end FringeInterval
end Hilbert16.CleanRoom.Route
