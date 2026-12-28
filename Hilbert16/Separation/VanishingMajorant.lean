import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Hilbert16.Blueprint.FlagGeometry
/-!
A positive-real holomorphic majorant of a vanishing strip error. Normally
convergent sums of slowly decaying exponentials dominate any prescribed
vanishing modulus while still tending uniformly to zero to the right.
This supplies a possible inward analytic perturbation in the proxy-side
construction of §3, lines 422–433.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

private noncomputable def slowExponential (t : ℝ) (z : ℂ) : ℂ := Complex.exp (-(z / (t : ℂ)))

private theorem slowExponential_norm_le_exp {t : ℝ} {z : ℂ}
    (ht : 1 ≤ t) (hz : -1 < z.re) : ‖slowExponential t z‖ ≤ Real.exp 1 := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  rw [slowExponential, Complex.norm_exp, Complex.neg_re, Complex.div_ofReal_re]
  apply Real.exp_le_exp.mpr
  rw [← neg_div]
  exact (div_le_one htpos).mpr (by linarith)

private theorem slowExponential_norm_le_one {t : ℝ} {z : ℂ}
    (ht : 1 ≤ t) (hz : 0 ≤ z.re) : ‖slowExponential t z‖ ≤ 1 := by
  rw [slowExponential, Complex.norm_exp, Complex.neg_re, Complex.div_ofReal_re]
  simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
    (neg_nonpos.mpr (div_nonneg hz (zero_le_one.trans ht)))

private theorem slowExponential_cosine {t : ℝ} {z : ℂ}
    (ht : 1 ≤ t) (him : |z.im| ≤ 1) : 1 / 2 ≤ Real.cos (z.im / t) := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hphase : |z.im / t| ≤ 1 := by
    rw [abs_div, abs_of_pos htpos]
    exact (div_le_one htpos).mpr (him.trans ht)
  have hphase' := abs_le.mp hphase
  have hsq : (z.im / t) ^ 2 ≤ 1 := by nlinarith
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := z.im / t)]

private theorem slowExponential_re_nonneg {t : ℝ} {z : ℂ}
    (ht : 1 ≤ t) (him : |z.im| ≤ 1) : 0 ≤ (slowExponential t z).re := by
  rw [slowExponential, Complex.exp_re]
  simp only [Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Real.cos_neg]
  exact mul_nonneg (Real.exp_pos _).le (by linarith [slowExponential_cosine ht him])

private theorem slowExponential_re_lower {t : ℝ} {z : ℂ}
    (ht : 1 ≤ t) (hz : z.re ≤ t) (him : |z.im| ≤ 1) :
    Real.exp (-1) / 2 ≤ (slowExponential t z).re := by
  have htpos : 0 < t := zero_lt_one.trans_le ht
  have hratio := (div_le_one htpos).mpr hz
  have hexp : Real.exp (-1) ≤ Real.exp (-(z.re / t)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [slowExponential, Complex.exp_re]
  simp only [Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re,
    Complex.div_ofReal_im, Real.cos_neg]
  simpa only [div_eq_mul_inv, one_mul] using mul_le_mul hexp (slowExponential_cosine ht him)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (Real.exp_pos _).le

/-- Every common vanishing modulus is eventually dominated on a unit
horizontal strip by the positive real part of a holomorphic function
which itself tends uniformly to zero as the real coordinate tends to infinity.
No continuity or measurability of the original modulus is required. -/
theorem exists_holomorphic_vanishing_strip_sector_majorant (error : VanishingModulus) :
    ∃ (h : ℂ → ℂ) (U : ℝ), 0 ≤ U ∧
      AnalyticOnNhd ℂ h {z : ℂ | -1 < z.re} ∧
      Tendsto h (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → 0 ≤ (h z).re) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → ‖h z‖ ≤ 2 * (h z).re) ∧
      ∀ z : ℂ, U ≤ z.re → |z.im| ≤ 1 → error.value z.re ≤ (h z).re := by
  classical
  have hcut (n : ℕ) : ∃ T : ℝ, 1 ≤ T ∧ (n : ℝ) ≤ T ∧
      ∀ u : ℝ, T ≤ u → error.value u ≤ (1 / 2 : ℝ) ^ n := by
    obtain ⟨V, hV⟩ := eventually_atTop.mp (error.tends_zero.eventually
      (gt_mem_nhds (pow_pos (show (0 : ℝ) < 1 / 2 by norm_num) n)))
    refine ⟨max 1 (max (n : ℝ) V), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    intro u hu
    exact (hV u ((le_max_right _ _).trans ((le_max_right _ _).trans hu))).le
  choose t ht htNat herror using hcut
  let c : ℝ := 4 * Real.exp 1
  let a : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  let f : ℕ → ℂ → ℂ := fun n z => ((c * a n : ℝ) : ℂ) * slowExponential (t n) z
  let h : ℂ → ℂ := fun z => ∑' n, f n z
  have hc : 0 < c := mul_pos (by norm_num) (Real.exp_pos _)
  have ha (n : ℕ) : 0 ≤ a n := pow_nonneg (by norm_num) _
  have hsuma : Summable a := summable_geometric_two
  have hsumBound : Summable (fun n => c * Real.exp 1 * a n) :=
    hsuma.mul_left (c * Real.exp 1)
  have hbound (n : ℕ) (z : ℂ) (hz : -1 < z.re) :
      ‖f n z‖ ≤ c * Real.exp 1 * a n := by
    dsimp only [f]
    rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg hc.le (ha n))]
    calc
      _ ≤ c * a n * Real.exp 1 := mul_le_mul_of_nonneg_left
        (slowExponential_norm_le_exp (ht n) hz) (mul_nonneg hc.le (ha n))
      _ = _ := by ring
  have hsummable {z : ℂ} (hz : -1 < z.re) : Summable (fun n => f n z) :=
    hsumBound.of_norm_bounded (fun n => hbound n z hz)
  have htermNonneg (n : ℕ) {z : ℂ} (him : |z.im| ≤ 1) : 0 ≤ (f n z).re := by
    dsimp only [f]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (mul_nonneg hc.le (ha n)) (slowExponential_re_nonneg (ht n) him)
  have htermSector (n : ℕ) {z : ℂ} (him : |z.im| ≤ 1) : ‖f n z‖ ≤ 2 * (f n z).re := by
    have hkernel : ‖slowExponential (t n) z‖ ≤ 2 * (slowExponential (t n) z).re := by
      rw [slowExponential, Complex.norm_exp, Complex.exp_re]
      simp only [Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re,
        Complex.div_ofReal_im, Real.cos_neg]
      nlinarith [mul_le_mul_of_nonneg_left (slowExponential_cosine (ht n) him)
        (Real.exp_pos (-(z.re / t n))).le]
    dsimp only [f]
    rw [norm_mul, Complex.norm_of_nonneg (mul_nonneg hc.le (ha n))]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [mul_le_mul_of_nonneg_left hkernel (mul_nonneg hc.le (ha n))]
  have hanalytic : AnalyticOnNhd ℂ h {z : ℂ | -1 < z.re} := by
    have hopen : IsOpen {z : ℂ | -1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    apply DifferentiableOn.analyticOnNhd _ hopen
    apply Complex.differentiableOn_tsum_of_summable_norm hsumBound _ hopen hbound
    intro n
    have hdiff : Differentiable ℂ (f n) := by
      dsimp only [f, slowExponential]
      fun_prop
    exact hdiff.differentiableOn
  have hlimit : Tendsto h (comap Complex.re atTop) (𝓝 0) := by
    have hsingle (n : ℕ) : Tendsto (fun z => f n z) (comap Complex.re atTop) (𝓝 0) := by
      have htpos : 0 < t n := zero_lt_one.trans_le (ht n)
      have hkernel : Tendsto (slowExponential (t n)) (comap Complex.re atTop) (𝓝 0) := by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        have hreal : Tendsto (fun z : ℂ => z.re / t n) (comap Complex.re atTop) atTop :=
          Tendsto.atTop_div_const htpos tendsto_comap
        simpa only [slowExponential, Complex.norm_exp, Complex.neg_re, Complex.div_ofReal_re,
          Function.comp_def, norm_zero] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp hreal
      simpa only [mul_zero] using hkernel.const_mul ((c * a n : ℝ) : ℂ)
    have hdominated : ∀ᶠ z in comap Complex.re atTop, ∀ n, ‖f n z‖ ≤ c * Real.exp 1 * a n := by
      filter_upwards [(tendsto_comap : Tendsto Complex.re (comap Complex.re atTop) atTop).eventually
        (eventually_ge_atTop (0 : ℝ))] with z hz n
      exact hbound n z (by linarith)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hsumBound hsingle hdominated
  refine ⟨h, t 0, zero_le_one.trans (ht 0), hanalytic, hlimit, ?_, ?_, ?_⟩
  · intro z hz him
    dsimp only [h]
    rw [Complex.re_tsum (hsummable (by linarith))]
    exact tsum_nonneg (fun n => htermNonneg n him)
  · intro z hz him
    have hsz : Summable (fun n => f n z) := hsummable (by linarith)
    have hnormSum : Summable (fun n => ‖f n z‖) := hsumBound.of_nonneg_of_le
      (fun n => norm_nonneg _) (fun n => hbound n z (by linarith))
    have hrealSum : Summable (fun n => (f n z).re) := Complex.reCLM.summable hsz
    calc
      ‖h z‖ ≤ ∑' n, ‖f n z‖ := norm_tsum_le_tsum_norm hnormSum
      _ ≤ ∑' n, 2 * (f n z).re :=
        hnormSum.tsum_le_tsum (fun n => htermSector n him) (hrealSum.mul_left 2)
      _ = 2 * (h z).re := by
        rw [tsum_mul_left]
        dsimp only [h]
        rw [Complex.re_tsum hsz]
  · intro z hz him
    have hznonneg : 0 ≤ z.re := (zero_le_one.trans (ht 0)).trans hz
    have hexists : ∃ n : ℕ, z.re < t (n + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_gt z.re
      refine ⟨n, hn.trans_le ?_⟩
      have hb := htNat (n + 1)
      simp only [Nat.cast_add, Nat.cast_one] at hb
      linarith
    let n := Nat.find hexists
    have hafter : z.re < t (n + 1) := Nat.find_spec hexists
    have hbefore : t n ≤ z.re := by
      by_cases hn : n = 0
      · simpa only [hn] using hz
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hnot := Nat.find_min hexists (show n - 1 < n by omega)
        have heq : n - 1 + 1 = n := by omega
        rw [heq] at hnot
        exact le_of_not_gt hnot
    have hsmall := herror n z.re hbefore
    have hterm : a n ≤ (f (n + 1) z).re := by
      have hlower := slowExponential_re_lower (ht (n + 1)) hafter.le him
      have hcoefficient := mul_le_mul_of_nonneg_left hlower
        (mul_nonneg hc.le (ha (n + 1)))
      have hexp : Real.exp 1 * Real.exp (-1) = 1 := by
        rw [← Real.exp_add]
        norm_num
      dsimp only [f]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      calc
        a n = c * a (n + 1) * (Real.exp (-1) / 2) := by
          dsimp only [c, a]
          rw [pow_succ]
          calc
            _ = (1 / 2 : ℝ) ^ n * (Real.exp 1 * Real.exp (-1)) := by rw [hexp, mul_one]
            _ = _ := by ring
        _ ≤ _ := hcoefficient
    calc
      error.value z.re ≤ a n := hsmall
      _ ≤ (f (n + 1) z).re := hterm
      _ ≤ (h z).re := by
        dsimp only [h]
        rw [Complex.re_tsum (hsummable (by linarith))]
        have hsz : Summable (fun j => f j z) := hsummable (by linarith)
        exact (Complex.reCLM.summable hsz).le_tsum (n + 1) (fun j _ => htermNonneg j him)

/-- A positive-real holomorphic majorant tending uniformly to zero can
dominate any prescribed vanishing error on the unit strip. -/
theorem exists_holomorphic_vanishing_strip_majorant (error : VanishingModulus) :
    ∃ (h : ℂ → ℂ) (U : ℝ), 0 ≤ U ∧
      AnalyticOnNhd ℂ h {z : ℂ | -1 < z.re} ∧
      Tendsto h (comap Complex.re atTop) (𝓝 0) ∧
      (∀ z : ℂ, 0 ≤ z.re → |z.im| ≤ 1 → 0 ≤ (h z).re) ∧
      ∀ z : ℂ, U ≤ z.re → |z.im| ≤ 1 → error.value z.re ≤ (h z).re := by
  obtain ⟨h, U, hU, hanalytic, hlimit, hpositive, _, hmajorant⟩ :=
    exists_holomorphic_vanishing_strip_sector_majorant error
  exact ⟨h, U, hU, hanalytic, hlimit, hpositive, hmajorant⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_holomorphic_vanishing_strip_majorant
#print axioms Hilbert16.Separation.exists_holomorphic_vanishing_strip_sector_majorant
