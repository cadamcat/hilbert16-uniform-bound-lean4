import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Pending.MixedChargeExpansion.ClusterAnalytic
import Hilbert16.MixedLayers.Rooms
/-! # Fixed coefficient margins and polynomial clock perturbations -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem dist_fst_bound {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] (x y : E × F) :
    dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _

theorem dist_snd_bound {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] (x y : E × F) :
    dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _

theorem coefficient_box_margin {S : MixedSpec} {A I P r : ℝ}
    (x y : MixedCoefficientPoint S)
    (hx : x ∈ mixedCoefficientBox S (5 / 4 * A) (5 / 4 * I) (5 / 4 * P))
    (hd : dist y x < r) (hrA : r ≤ A / 8) (hrI : r ≤ I / 8) (hrP : r ≤ P / 8) :
    y ∈ mixedCoefficientBox S (3 / 2 * A) (3 / 2 * I) (3 / 2 * P) := by
  have hr0 : 0 < r := dist_nonneg.trans_lt hd
  have h1 : ‖y.1 - x.1‖ < r := by simpa only [dist_eq_norm] using (dist_fst_bound y x).trans_lt hd
  have h2 : ‖y.2.1 - x.2.1‖ < r := by
    simpa only [dist_eq_norm] using ((dist_fst_bound y.2 x.2).trans (dist_snd_bound y x)).trans_lt hd
  have h3 : ‖y.2.2.1 - x.2.2.1‖ < r := by
    simpa only [dist_eq_norm] using ((dist_fst_bound y.2.2 x.2.2).trans ((dist_snd_bound y.2 x.2).trans (dist_snd_bound y x))).trans_lt hd
  have h4 : ‖y.2.2.2 - x.2.2.2‖ < r := by
    simpa only [dist_eq_norm] using ((dist_snd_bound y.2.2 x.2.2).trans ((dist_snd_bound y.2 x.2).trans (dist_snd_bound y x))).trans_lt hd
  have hs : ‖y.2.2.1 - (S.stateCenter : ℂ)‖ ≤ ‖y.2.2.1 - x.2.2.1‖ + ‖x.2.2.1 - (S.stateCenter : ℂ)‖ :=
    by simpa only [dist_eq_norm] using dist_triangle y.2.2.1 x.2.2.1 (S.stateCenter : ℂ)
  have hp : ‖y.2.2.2 - complexify S.parameterCenter‖ ≤
      ‖y.2.2.2 - x.2.2.2‖ + ‖x.2.2.2 - complexify S.parameterCenter‖ := by
    simpa only [dist_eq_norm] using dist_triangle y.2.2.2 x.2.2.2 (complexify S.parameterCenter)
  exact ⟨by linarith [norm_le_norm_sub_add y.1 x.1, hx.1],
    by linarith [norm_le_norm_sub_add y.2.1 x.2.1,hx.2.1],
    by linarith [hx.2.2.1],by linarith [hx.2.2.2]⟩

theorem exists_coefficient_ball_radius {S : MixedSpec} (G : MixedTreeCoefficients S) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ q : (ℂ × ℂ) × MixedCoefficientPoint S,
      q.2 ∈ mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius) →
      ∀ z ∈ Metric.ball q r, z.2 ∈ mixedCoefficientBox S (3 / 2 * (mixedTreeSize G).amplitude)
        (3 / 2 * (mixedTreeSize G).inputRadius) (3 / 2 * (mixedTreeSize G).parameterRadius) := by
  let r := min 1 (min ((mixedTreeSize G).amplitude / 8)
    (min ((mixedTreeSize G).inputRadius / 8) ((mixedTreeSize G).parameterRadius / 8)))
  have ha := (mixedTreeSize G).amplitude_positive
  have hi := (mixedTreeSize G).input_positive
  have hp := (mixedTreeSize G).parameter_positive
  refine ⟨r,by dsimp [r]; positivity,min_le_left _ _,fun q hq z hz => ?_⟩
  apply coefficient_box_margin q.2 z.2 hq ((dist_snd_bound z q).trans_lt hz)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

theorem clock_ball_estimates {S : MixedSpec} {c₀ r : ℝ} (hc₀ : 0 ≤ c₀) (hr : r ≤ 1)
    (z q : (ℂ × ℂ) × MixedCoefficientPoint S) (hz : z ∈ Metric.ball q r) :
    ‖z.1.1 - q.1.1‖ ≤ 1 ∧ ‖z.1.2 - q.1.2‖ ≤ 1 ∧ |z.1.1.re - q.1.1.re| ≤ 1 ∧
      ‖z.1.2 - (c₀ : ℂ) * z.1.1‖ ≤ ‖q.1.2 - (c₀ : ℂ) * q.1.1‖ + (1 + c₀) := by
  have hL : ‖z.1.1 - q.1.1‖ ≤ 1 := by
    simpa only [dist_eq_norm] using (((dist_fst_bound z.1 q.1).trans (dist_fst_bound z q)).trans_lt hz).le.trans hr
  have hW : ‖z.1.2 - q.1.2‖ ≤ 1 := by
    simpa only [dist_eq_norm] using (((dist_snd_bound z.1 q.1).trans (dist_fst_bound z q)).trans_lt hz).le.trans hr
  refine ⟨hL,hW,?_,?_⟩
  · have h : |z.1.1.re - q.1.1.re| ≤ ‖z.1.1 - q.1.1‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (z.1.1 - q.1.1)
    exact h.trans hL
  · have he : z.1.2 - (c₀ : ℂ) * z.1.1 = (q.1.2 - (c₀ : ℂ) * q.1.1) +
        ((z.1.2 - q.1.2) - (c₀ : ℂ) * (z.1.1 - q.1.1)) := by ring
    rw [he]
    have hn : ‖(c₀ : ℂ)‖ = c₀ := by simp [Complex.norm_real,abs_of_nonneg hc₀]
    have hb := norm_sub_le (z.1.2 - q.1.2) ((c₀ : ℂ) * (z.1.1 - q.1.1))
    rw [norm_mul,hn] at hb
    nlinarith [norm_add_le (q.1.2 - (c₀ : ℂ) * q.1.1)
      ((z.1.2 - q.1.2) - (c₀ : ℂ) * (z.1.1 - q.1.1)),mul_le_mul_of_nonneg_left hL hc₀]

/-- A bounded clock perturbation costs one degree in the polynomial clock bound. -/
theorem polynomial_clock_perturbation (σ : ℕ) (L L' : ℂ)
    (hT : (2 : ℝ) ^ (σ + 2) ≤ L.re) (hp : ‖L‖ ≤ L.re ^ σ) (hd : ‖L' - L‖ ≤ 1) :
    L.re / 2 ≤ L'.re ∧ ‖L'‖ ≤ L'.re ^ (σ + 1) := by
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ (σ + 2) := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ (σ + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht4 : 4 ≤ L.re := h4.trans hT
  have ht0 : 0 ≤ L.re := by linarith
  have hRe0 : |L'.re - L.re| ≤ ‖L' - L‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (L' - L)
  have hRe : |L'.re - L.re| ≤ 1 := hRe0.trans hd
  have hhalf : L.re / 2 ≤ L'.re := by have := (abs_le.mp hRe).1; linarith
  refine ⟨hhalf,?_⟩
  have hpow1 : 1 ≤ L.re ^ σ := one_le_pow₀ (by linarith)
  have hnorm : ‖L'‖ ≤ L.re ^ σ + 1 := by linarith [norm_le_norm_sub_add L' L]
  calc ‖L'‖ ≤ 2 * L.re ^ σ := by linarith
    _ ≤ (L.re / 2) ^ (σ + 1) := by
      rw [div_pow,pow_succ L.re]
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (σ + 1))).mpr
      have ht : (2 : ℝ) ^ (σ + 1) * 2 ≤ L.re := by simpa only [pow_succ] using hT
      nlinarith [mul_le_mul_of_nonneg_right ht (pow_nonneg ht0 σ)]
    _ ≤ L'.re ^ (σ + 1) := pow_le_pow_left₀ (by positivity) hhalf _

end Hilbert16.MixedLayers.MixedChargeExpansion
