import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.EliminationNumerics.Basic
/-! # The estimates of a normalized residual derivative

Every scale on the converted residual chain diverges and is
bounded by the logarithmic size of the promoted width. Its product
therefore has a power of that logarithmic size as upper bound and
one as lower bound. The physical feedback is the width times a
fixed logarithmic power and tends to zero.
Source: `05-elimination.tex:120–175`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- The normalized product has ratio one, and its magnitude has the
required logarithmic bounds. -/
theorem residual_product_estimates {n : ℕ} (u : ℕ → Space n) (w d : ℕ → ℝ)
    (diverges : ∀ i, Tendsto (fun a => u a i) atTop atTop)
    (K : ℝ) (positive : 0 < K)
    (growth : ∀ᶠ a in atTop, ∀ i, u a i ≤ K * (1 + |Real.log (w a)|))
    (exactDerivative : ∀ᶠ a in atTop, |d a| = ∏ i, u a i) :
    Tendsto (fun a => |d a| / ∏ i, u a i) atTop (𝓝 1) ∧
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ᶠ a in atTop,
      1 ≤ |d a| ∧ |d a| ≤ B * (1 + |Real.log (w a)|)^N := by
  have large : ∀ᶠ a in atTop, ∀ i, 1 ≤ u a i := by
    apply eventually_all.mpr
    intro i
    exact (diverges i).eventually (eventually_ge_atTop 1)
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [large,exactDerivative] with a ha hd
    have pos : 0 < ∏ i, u a i := Finset.prod_pos fun i _ => lt_of_lt_of_le one_pos (ha i)
    rw [hd,div_self pos.ne']
  · refine ⟨K^n,pow_pos positive _,n,?_⟩
    filter_upwards [large,growth,exactDerivative] with a ha hg hd
    rw [hd]
    constructor
    · calc (1 : ℝ) = ∏ _i : Fin n, 1 := by simp
        _ ≤ ∏ i, u a i := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => ha i)
    · calc (∏ i, u a i) ≤ ∏ _i : Fin n, K * (1 + |Real.log (w a)|) :=
        Finset.prod_le_prod₀ (fun i _ => (zero_le_one.trans (ha i))) (fun i _ => hg i)
      _ = K^n * (1 + |Real.log (w a)|)^n := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]

/-- A fixed logarithmic bound for the physical derivative gives
vanishing feedback. The positivity is needed only on the common
tail. -/
theorem residual_feedback_limit {w d : ℕ → ℝ} (lim : Tendsto w atTop (𝓝 0))
    (pos : ∀ᶠ a in atTop, 0 < w a) (K : ℝ) (hK : 0 < K) (N : ℕ)
    (bound : ∀ᶠ a in atTop, |d a| ≤ K * (1 + |Real.log (w a)|)^N) :
    Tendsto (fun a => w a * d a) atTop (𝓝 0) := by
  have right : Tendsto w atTop (𝓝[>] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨lim,pos⟩
  have decay := ((EliminationNumerics.tendsto_logLoss_mul_pow_nhdsGT N 1 le_rfl).comp right).const_mul K
  rw [mul_zero] at decay
  apply squeeze_zero_norm' _ decay
  filter_upwards [pos,bound] with a ha hb
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos ha]
  calc w a * |d a| ≤ w a * (K * (1 + |Real.log (w a)|)^N) := mul_le_mul_of_nonneg_left hb ha.le
    _ = K * ((1 + |Real.log (w a)|)^N * w a^1) := by rw [pow_one]; ring

#print axioms residual_product_estimates
#print axioms residual_feedback_limit

end Hilbert16.CleanRoom
