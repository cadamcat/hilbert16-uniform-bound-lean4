import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.BigOperators.Fin
import Hilbert16.Preparation.ComplexWeierstrassDivision
import Hilbert16.Preparation.LocalComplexification
import Hilbert16.Preparation.RealSlice
import Hilbert16.Preparation.RegularComplexification
import Hilbert16.Preparation.Statements
/-!
# Real analytic Weierstrass division

A real analytic germ can be divided by a germ of finite distinguished-axis
order. The quotient is real analytic and the remainder is a finite sum of
lower coordinate powers with real analytic parameter coefficients.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology

/-- A regular real analytic divisor admits an analytic quotient and a finite analytic remainder. -/
theorem AnalyticAt.exists_real_weierstrass_division {n d : ℕ}
    {f g : Space (n + 1) → ℝ}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (horder : analyticOrderAt (fun t : ℝ => f (Fin.snoc (0 : Space n) t)) 0 =
      (d : ℕ∞)) :
    ∃ (q : Space n × ℝ → ℝ) (c : Fin d → Space n → ℝ),
      AnalyticAt ℝ q 0 ∧ (∀ k, AnalyticAt ℝ (c k) 0) ∧
      ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
        g (Fin.snoc z.1 z.2) = f (Fin.snoc z.1 z.2) * q z +
          ∑ k : Fin d, c k z.1 * z.2 ^ (k : ℕ) := by
  obtain ⟨F, hF, hfext, hForder⟩ :=
    AnalyticAt.exists_regular_complexification hf horder
  obtain ⟨H, hH, hgext⟩ := AnalyticAt.exists_complexification hg
  let T : ((Fin n → ℂ) × ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    ContinuousLinearMap.pi
      (Fin.snoc (fun j : Fin n =>
        (ContinuousLinearMap.proj j : (Fin n → ℂ) →L[ℂ] ℂ).comp
          (ContinuousLinearMap.fst ℂ (Fin n → ℂ) ℂ))
        (ContinuousLinearMap.snd ℂ (Fin n → ℂ) ℂ))
  have hT (z : (Fin n → ℂ) × ℂ) : T z = Fin.snoc z.1 z.2 := by
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [T, ContinuousLinearMap.pi_apply]
    · simp [T, ContinuousLinearMap.pi_apply]
  let G : ((Fin n → ℂ) × ℂ) → ℂ := fun z => H (T z)
  have hG : AnalyticAt ℂ G 0 :=
    hH.comp_of_eq (T.analyticAt 0) (map_zero T)
  obtain ⟨Q, R, hQ, hR, hdegree, hdivision⟩ :=
    AnalyticAt.exists_complex_weierstrass_division hF hG hForder
  let S : Space n × ℝ →L[ℝ] Space (n + 1) :=
    ContinuousLinearMap.pi
      (Fin.snoc (fun j : Fin n =>
        (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (Space n) ℝ))
        (ContinuousLinearMap.snd ℝ (Space n) ℝ))
  have hS (z : Space n × ℝ) : S z = Fin.snoc z.1 z.2 := by
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [S, ContinuousLinearMap.pi_apply]
    · simp [S, ContinuousLinearMap.pi_apply]
  have hStend : Tendsto S (𝓝 (0 : Space n × ℝ)) (𝓝 (0 : Space (n + 1))) := by
    simpa only [map_zero] using S.continuous.tendsto (0 : Space n × ℝ)
  let C : Space n →L[ℝ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi (fun j => Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ))
  let J : Space n × ℝ →L[ℝ] ((Fin n → ℂ) × ℂ) :=
    C.prodMap Complex.ofRealCLM
  have hJ (z : Space n × ℝ) :
      J z = ((fun j => (z.1 j : ℂ)), (z.2 : ℂ)) := rfl
  have hJtend : Tendsto J (𝓝 (0 : Space n × ℝ))
      (𝓝 (0 : (Fin n → ℂ) × ℂ)) := by
    simpa only [map_zero] using J.continuous.tendsto (0 : Space n × ℝ)
  have hTreal (z : Space n × ℝ) : T (J z) = fun j => ((S z) j : ℂ) := by
    rw [hT, hJ, hS]
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j <;> simp
  have hfreal : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      F (J z) = (f (Fin.snoc z.1 z.2) : ℂ) := by
    filter_upwards [hStend.eventually hfext] with z hz
    simpa only [hJ, hS, Fin.snoc_castSucc, Fin.snoc_last] using hz
  have hgreal : ∀ᶠ z in 𝓝 (0 : Space n × ℝ),
      G (J z) = (g (Fin.snoc z.1 z.2) : ℂ) := by
    filter_upwards [hStend.eventually hgext] with z hz
    change H (T (J z)) = (g (Fin.snoc z.1 z.2) : ℂ)
    rw [hTreal]
    simpa only [hS] using hz
  have hQr : AnalyticAt ℝ (fun z => Q (J z)) 0 :=
    (hQ.restrictScalars (𝕜 := ℝ)).comp_of_eq (J.analyticAt 0) (map_zero J)
  have hq : AnalyticAt ℝ (fun z : Space n × ℝ => (Q (J z)).re) 0 :=
    (Complex.reCLM.analyticAt (Q (J 0))).comp
      (f := fun z : Space n × ℝ => Q (J z)) (x := 0) hQr
  have hc (k : Fin d) :
      AnalyticAt ℝ (fun x : Space n => ((R (C x)).coeff (k : ℕ)).re) 0 := by
    have hh : AnalyticAt ℂ (fun a => (R a).coeff (k : ℕ))
        (fun j : Fin n => ((0 : Space n) j : ℂ)) := by
      have hzero : (fun j : Fin n => ((0 : Space n) j : ℂ)) =
          (0 : Fin n → ℂ) := by
        ext j
        simp
      rw [hzero]
      exact hR (k : ℕ)
    exact analyticAt_realPart_realSlice hh
  have hCtend : Tendsto C (𝓝 (0 : Space n)) (𝓝 (0 : Fin n → ℂ)) := by
    simpa only [map_zero] using C.continuous.tendsto (0 : Space n)
  have hCfst : Tendsto (fun z : Space n × ℝ => C z.1)
      (𝓝 0) (𝓝 (0 : Fin n → ℂ)) :=
    hCtend.comp (continuous_fst.tendsto (0 : Space n × ℝ))
  have hpoly (p : Polynomial ℂ) (hpdeg : p.degree < d) (t : ℝ) :
      (p.eval (t : ℂ)).re = ∑ k : Fin d, (p.coeff (k : ℕ)).re * t ^ (k : ℕ) := by
    by_cases hp : p = 0
    · simp [hp]
    have hnat : p.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt hp).mpr hpdeg
    rw [Polynomial.eval_eq_sum_range' hnat]
    change Complex.reCLM (∑ k ∈ Finset.range d, p.coeff k * (t : ℂ) ^ k) = _
    rw [map_sum]
    calc
      ∑ k ∈ Finset.range d, Complex.reCLM (p.coeff k * (t : ℂ) ^ k) =
          ∑ k ∈ Finset.range d, (p.coeff k).re * t ^ k := by
        apply Finset.sum_congr rfl
        intro k _
        change (p.coeff k * (t : ℂ) ^ k).re = (p.coeff k).re * t ^ k
        rw [← Complex.ofReal_pow]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      _ = ∑ k : Fin d, (p.coeff (k : ℕ)).re * t ^ (k : ℕ) :=
        (Fin.sum_univ_eq_sum_range (fun k : ℕ => (p.coeff k).re * t ^ k) d).symm
  refine ⟨(fun z => (Q (J z)).re), (fun k x => ((R (C x)).coeff (k : ℕ)).re), hq, hc, ?_⟩
  filter_upwards [hfreal, hgreal, hJtend.eventually hdivision,
    hCfst.eventually hdegree] with z hfz hgz hdz hdr
  change G (J z) = F (J z) * Q (J z) + (R (C z.1)).eval (z.2 : ℂ) at hdz
  rw [hfz, hgz] at hdz
  have hre := congrArg Complex.re hdz
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, hpoly (R (C z.1)) hdr z.2] using hre

end Hilbert16.Preparation
