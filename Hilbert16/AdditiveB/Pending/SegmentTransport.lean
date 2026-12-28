import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveB.ComparisonDefs
/-! # Transport with forcing along one gentle segment -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set MeasureTheory intervalIntegral
open Filter
open scoped ComplexConjugate Topology

private lemma segment_hasDerivAt (a d : ℂ) (τ : ℝ) :
    HasDerivAt (fun s : ℝ => a + (s : ℂ) * d) d τ := by
  have h1 : HasDerivAt (fun z : ℂ => z * d) d (τ : ℂ) := hasDerivAt_mul_const d
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * d) d τ := HasDerivAt.comp_ofReal h1
  exact (hasDerivAt_const_add_iff a).mpr h2

private lemma hasDerivAt_norm_sq_segment {f : ℝ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f x) * f').re) x := by
  have hre : HasDerivAt (fun s : ℝ => (f s).re) f'.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
  have him : HasDerivAt (fun s : ℝ => (f s).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf
  have hre2 : HasDerivAt (fun s => (f s).re * (f s).re)
      (2 * (f x).re * f'.re) x := by
    have h := hre.mul hre
    convert h using 1 <;> ring
  have him2 : HasDerivAt (fun s => (f s).im * (f s).im)
      (2 * (f x).im * f'.im) x := by
    have h := him.mul him
    convert h using 1 <;> ring
  have hsum := hre2.add him2
  convert hsum using 1
  · ext s
    rw [Complex.sq_norm, Complex.normSq_apply]
    rfl
  · simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring

private lemma segment_log_norm_deriv {a d : ℂ} {τ : ℝ}
    (h0 : a + (τ : ℂ) * d ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.log ‖a + (s : ℂ) * d‖)
      ((d / (a + (τ : ℂ) * d)).re) τ := by
  let γ : ℝ → ℂ := fun s => a + (s : ℂ) * d
  have hγ := segment_hasDerivAt a d τ
  have hz : γ τ ≠ 0 := h0
  have hnorm : 0 < ‖γ τ‖ := norm_pos_iff.mpr hz
  have hnormsq : ‖γ τ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hnorm.ne'
  have hlog := (hasDerivAt_norm_sq_segment hγ).log hnormsq
  have heq : (fun s : ℝ => 2 * Real.log ‖γ s‖) =ᶠ[𝓝 τ]
      (fun s : ℝ => Real.log (‖a + (s : ℂ) * d‖ ^ 2)) := by
    filter_upwards with s
    simp [Real.log_pow, γ]
  have hlog' := (hlog.congr_of_eventuallyEq heq).const_mul (1 / 2 : ℝ)
  have hfinal : HasDerivAt (fun s : ℝ => Real.log ‖γ s‖)
      ((1 / 2 : ℝ) * ((2 * (conj (γ τ) * d).re) / ‖γ τ‖ ^ 2)) τ := by
    convert hlog' using 1 <;> simp [Function.comp_def, mul_assoc]
  have hcoeff : (1 / 2 : ℝ) * ((2 * (conj (γ τ) * d).re) / ‖γ τ‖ ^ 2) = (d / γ τ).re := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im, pow_two]
    field_simp [hnormsq]
    <;> ring
  rw [hcoeff] at hfinal
  simpa [γ] using hfinal

private lemma segment_damping_lower {Δ : ℤ} {d z : ℂ}
    (hdir : 0 ≤ (Δ : ℝ) * d.re) (hslope : 8 * ‖d‖ ≤ 9 * |d.re|)
    (hz : ‖z‖ ≤ 1 / 4) :
    (23 / 32 : ℝ) * |(Δ : ℝ)| * |d.re| ≤ ((Δ : ℂ) * (1 + z) * d).re := by
  have hcoeff : ((Δ : ℂ) * (1 + z) * d).re =
      (Δ : ℝ) * d.re + (Δ : ℝ) * (z * d).re := by
    simp [Complex.mul_re, Complex.mul_im]
    <;> ring
  have hbase : (Δ : ℝ) * d.re = |(Δ : ℝ)| * |d.re| := by
    calc
      (Δ : ℝ) * d.re = |(Δ : ℝ) * d.re| := (abs_of_nonneg hdir).symm
      _ = |(Δ : ℝ)| * |d.re| := abs_mul _ _
  have herr : |(Δ : ℝ) * (z * d).re| ≤ |(Δ : ℝ)| * (1 / 4) * ‖d‖ := by
    calc
      |(Δ : ℝ) * (z * d).re| = |(Δ : ℝ)| * |(z * d).re| := abs_mul _ _
      _ ≤ |(Δ : ℝ)| * ‖z * d‖ := mul_le_mul_of_nonneg_left
        (Complex.abs_re_le_norm _) (abs_nonneg _)
      _ = |(Δ : ℝ)| * (‖z‖ * ‖d‖) := by rw [norm_mul]
      _ ≤ |(Δ : ℝ)| * (1 / 4 * ‖d‖) := by
        gcongr
      _ = |(Δ : ℝ)| * (1 / 4) * ‖d‖ := by ring
  have hsloped : |(Δ : ℝ)| * (1 / 4) * ‖d‖ ≤
      |(Δ : ℝ)| * (9 / 32) * |d.re| := by
    have hs := mul_le_mul_of_nonneg_left hslope (abs_nonneg (Δ : ℝ))
    nlinarith [abs_nonneg (Δ : ℝ), abs_nonneg d.re, norm_nonneg d]
  rw [hcoeff, hbase]
  have herr' : (Δ : ℝ) * (z * d).re ≥ -(|(Δ : ℝ)| * (1 / 4) * ‖d‖) := by
    have := (abs_le.mp herr).1
    exact this
  nlinarith [hsloped]

private lemma segment_power_re {κ : ℝ} {z d : ℂ} (hz : z ≠ 0) :
    (((κ : ℂ) / z) * d).re = κ * (d / z).re := by
  have h : ((κ : ℂ) / z) * d = (κ : ℂ) * (d / z) := by
    field_simp [hz]
  rw [h]
  simp [Complex.mul_re]

/- Proof sketch. Put `σ τ := a + τ (b - a)`, `α σ := Δ (1 + Z σ) + κ / σ` and
`A τ := ∫₀^τ α (σ s) (b - a) ds` (continuous integrand on `[0, 1]`: `Z ∘ σ` continuous, `σ ≠ 0`).
Then `f τ := e (σ τ) exp (A τ)` is continuous on `[0, 1]`, has derivative
`F (σ τ) (b - a) exp (A τ)` on `(0, 1)`, so `e b = exp (-A 1) (e a + ∫₀¹ F (σ τ) (b - a) exp (A τ))`.
Real parts: `Re (Δ (1 + Z) (b - a)) ≥ Δ Re (b - a) - |Δ| ‖b - a‖ / 4 ≥ (23/32) |Δ| |Re (b - a)|`
by `hdir`, `‖Z‖ ≤ 1/4` and `hslope`; and `κ Re ((b - a) / σ s)` is the derivative of
`κ log ‖σ s‖`, so `Re (A 1 - A τ) ≥ (23/32) |Δ| |Re (b - a)| (1 - τ) + κ (log ‖b‖ - log ‖σ τ‖)`.
Hence `|exp (A τ - A 1)| ≤ exp (-(23/32) |Δ| |Re (b - a)| (1 - τ)) (‖σ τ‖ / ‖b‖) ^ κ`; multiply
by `‖b‖ ^ κ`.
Tools: `intervalIntegral.integral_hasDerivAt_right` (derivative of `A`),
`intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le` (FTC for `e (σ τ) exp (A τ)`),
`HasDerivAt.comp` along the affine `σ` (`ℂ` as a normed `ℝ`-algebra), `Complex.hasDerivAt_exp`;
for the power term, `log ‖σ s‖ = log (normSq (σ s)) / 2` has derivative `Re ((b - a) / σ s)`
(`Real.hasDerivAt_log`, `normSq` is a real polynomial in `τ`). -/
/-- Variation of constants along one segment for the scalar transport operator
`e' + (Δ (1 + Z) + κ / w) e = F`, in the damping direction of `Δ`, conjugated by `|w| ^ κ`: the
start value is damped at rate `(23/32) |Δ|` per unit of real progress, with no loss from the
power term. Source: `06-additive.tex:333–347,594–604`. -/
theorem residual_segment_transport {e F Z : ℂ → ℂ} {a b : ℂ} {Δ : ℤ} {κ : ℝ}
    (h0 : ∀ τ ∈ Icc (0 : ℝ) 1, a + (τ : ℂ) * (b - a) ≠ 0)
    (hZ : ∀ τ ∈ Icc (0 : ℝ) 1, ‖Z (a + (τ : ℂ) * (b - a))‖ ≤ 1 / 4)
    (hZc : ContinuousOn (fun τ : ℝ => Z (a + (τ : ℂ) * (b - a))) (Icc 0 1))
    (hFc : ContinuousOn (fun τ : ℝ => F (a + (τ : ℂ) * (b - a))) (Icc 0 1))
    (hec : ContinuousOn (fun τ : ℝ => e (a + (τ : ℂ) * (b - a))) (Icc 0 1))
    (he : ∀ τ ∈ Ioo (0 : ℝ) 1, HasDerivAt e
      (F (a + (τ : ℂ) * (b - a)) - ((Δ : ℂ) * (1 + Z (a + (τ : ℂ) * (b - a))) +
        (κ : ℂ) / (a + (τ : ℂ) * (b - a))) * e (a + (τ : ℂ) * (b - a)))
      (a + (τ : ℂ) * (b - a)))
    (hdir : 0 ≤ (Δ : ℝ) * (b - a).re) (hslope : 8 * ‖b - a‖ ≤ 9 * |(b - a).re|) :
    Real.rpow ‖b‖ κ * ‖e b‖ ≤
      Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re|)) * (Real.rpow ‖a‖ κ * ‖e a‖) +
      ‖b - a‖ * ∫ τ in (0 : ℝ)..1,
          Real.exp (-(23 / 32 * |(Δ : ℝ)| * |(b - a).re| * (1 - τ))) *
            (Real.rpow ‖a + (τ : ℂ) * (b - a)‖ κ * ‖F (a + (τ : ℂ) * (b - a))‖) := by
  let d : ℂ := b - a
  let γ : ℝ → ℂ := fun τ => a + (τ : ℂ) * d
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ1 : γ 1 = b := by simp [γ, d]
  have h0γ : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ≠ 0 := by
    intro τ hτ
    simpa [γ, d] using h0 τ hτ
  have hZc' : ContinuousOn (fun τ : ℝ => Z (γ τ)) (Icc 0 1) := by
    simpa [γ, d] using hZc
  have hFc' : ContinuousOn (fun τ : ℝ => F (γ τ)) (Icc 0 1) := by
    simpa [γ, d] using hFc
  have hec' : ContinuousOn (fun τ : ℝ => e (γ τ)) (Icc 0 1) := by
    simpa [γ, d] using hec
  have hγc : Continuous γ := by fun_prop
  have hγinv : ContinuousOn (fun τ : ℝ => (γ τ)⁻¹) (Icc 0 1) :=
    hγc.continuousOn.inv₀ (fun τ hτ => h0γ τ hτ)
  let c : ℝ → ℂ := fun τ => (Δ : ℂ) * (1 + Z (γ τ)) +
    (κ : ℂ) * (γ τ)⁻¹
  let G : ℝ → ℂ := fun τ => c τ * d
  have hcCont : ContinuousOn c (Icc 0 1) := by
    dsimp [c]
    exact (continuousOn_const.mul (continuousOn_const.add hZc')).add
      (continuousOn_const.mul hγinv)
  have hGCont : ContinuousOn G (Icc 0 1) := by
    dsimp [G]
    exact hcCont.mul continuousOn_const
  have hGInt : IntervalIntegrable G volume 0 1 :=
    hGCont.intervalIntegrable_of_Icc zero_le_one
  let A : ℝ → ℂ := fun τ => ∫ s in (0 : ℝ)..τ, G s
  have hACont : ContinuousOn A (Icc 0 1) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hGInt
      (a := (0 : ℝ)) left_mem_uIcc
    simpa [A, uIcc_of_le zero_le_one] using h
  have hADeriv {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt A (G τ) τ := by
    dsimp [A]
    have hGτInt : IntervalIntegrable G volume 0 τ :=
      (hGCont.mono (Icc_subset_Icc_right hτ.2.le)).intervalIntegrable_of_Icc hτ.1.le
    have hGoo := hGCont.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right hGτInt
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hGoo τ hτ)
      (hGoo.continuousAt (Ioo_mem_nhds hτ.1 hτ.2))
  let P : ℝ → ℂ := fun τ => e (γ τ) * Complex.exp (A τ)
  have hPCont : ContinuousOn P (Icc 0 1) := by
    dsimp [P]
    refine hec'.mul ?_
    fun_prop
  let S : ℝ → ℂ := fun τ => F (γ τ) * d * Complex.exp (A τ)
  have hSCont : ContinuousOn S (Icc 0 1) := by
    dsimp [S]
    exact (hFc'.mul continuousOn_const).mul (by fun_prop)
  have hPDeriv (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt P (S τ) τ := by
    have hγ' := segment_hasDerivAt a d τ
    have heτ := he τ (by simpa [γ, d] using hτ)
    have hcomp := HasFDerivAt.comp_hasDerivAt τ
      (HasDerivAt.complexToReal_fderiv heτ) hγ'
    have hcτ : c τ = (Δ : ℂ) * (1 + Z (γ τ)) + (κ : ℂ) / γ τ := by
      dsimp [c]
      rw [div_eq_mul_inv]
    have hEcurve : HasDerivAt (fun s : ℝ => e (γ s))
        ((F (γ τ) - c τ * e (γ τ)) * d) τ := by
      simpa [γ, d, Function.comp_def, hcτ] using hcomp
    have hExp : HasDerivAt (fun s : ℝ => Complex.exp (A s))
        (Complex.exp (A τ) * G τ) τ := by
      simpa [Function.comp_def] using
        (Complex.hasDerivAt_exp (A τ)).comp τ (hADeriv hτ)
    have hProd := hEcurve.mul hExp
    convert hProd using 1 <;> dsimp [P, S, G] <;> ring
  have hSInt : IntervalIntegrable S volume 0 1 :=
    hSCont.intervalIntegrable_of_Icc zero_le_one
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hPCont (fun τ hτ => hPDeriv τ hτ) hSInt
  have hFTCend : (∫ τ in (0 : ℝ)..1, S τ) =
      e b * Complex.exp (A 1) - e a := by
    change (∫ τ in (0 : ℝ)..1, S τ) =
      e (γ 1) * Complex.exp (A 1) - e (γ 0) * Complex.exp (A 0) at hFTC
    simpa [hγ1, hγ0, A] using hFTC
  have hNormCont : ContinuousOn (fun τ : ℝ => ‖γ τ‖) (Icc 0 1) :=
    continuous_norm.comp_continuousOn hγc.continuousOn
  have hLogNormCont : ContinuousOn (fun τ : ℝ => Real.log ‖γ τ‖) (Icc 0 1) :=
    hNormCont.log (fun τ hτ => (norm_pos_iff.mpr (h0γ τ hτ)).ne')
  have hDivCont : ContinuousOn (fun τ : ℝ => d / γ τ) (Icc 0 1) :=
    continuousOn_const.div hγc.continuousOn (fun τ hτ => h0γ τ hτ)
  have hRatioCont : ContinuousOn (fun τ : ℝ => (d / γ τ).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn hDivCont
  let c₀ : ℝ := (23 / 32) * |(Δ : ℝ)| * |d.re|
  let M : ℝ → ℝ := fun τ => c₀ * τ + κ * Real.log ‖γ τ‖
  let M' : ℝ → ℝ := fun τ => c₀ + κ * (d / γ τ).re
  have hMCont : ContinuousOn M (Icc 0 1) := by
    dsimp [M]
    exact (continuousOn_const.mul continuousOn_id).add
      (continuousOn_const.mul hLogNormCont)
  have hM'Cont : ContinuousOn M' (Icc 0 1) := by
    dsimp [M']
    exact continuousOn_const.add (continuousOn_const.mul hRatioCont)
  have hKernel (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      Real.rpow ‖b‖ κ * Real.exp ((A τ - A 1).re) ≤
        Real.exp (-c₀ * (1 - τ)) * Real.rpow ‖γ τ‖ κ := by
    have hAReCont : ContinuousOn (fun s : ℝ => (A s).re) (Icc τ 1) :=
      (Complex.continuous_re.comp_continuousOn hACont).mono
        (Icc_subset_Icc_left hτ.1)
    have hAReInt : IntervalIntegrable (fun s : ℝ => (A s).re) volume τ 1 :=
      hAReCont.intervalIntegrable_of_Icc hτ.2
    have hAReDeriv (s : ℝ) (hs : s ∈ Ioo τ 1) :
        HasDerivAt (fun u : ℝ => (A u).re) (G s).re s := by
      have hs01 : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt hτ.1 hs.1, hs.2⟩
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hADeriv hs01)
    have hGReCont : ContinuousOn (fun s : ℝ => (G s).re) (Icc τ 1) :=
      (Complex.continuous_re.comp_continuousOn hGCont).mono
        (Icc_subset_Icc_left hτ.1)
    have hGReInt : IntervalIntegrable (fun s : ℝ => (G s).re) volume τ 1 :=
      hGReCont.intervalIntegrable_of_Icc hτ.2
    have hAFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.2
      hAReCont hAReDeriv hGReInt
    have hMInt : IntervalIntegrable M' volume τ 1 :=
      (hM'Cont.mono (Icc_subset_Icc_left hτ.1)).intervalIntegrable_of_Icc hτ.2
    have hMDeriv (s : ℝ) (hs : s ∈ Ioo τ 1) : HasDerivAt M (M' s) s := by
      have hs01 : s ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_lt hτ.1 hs.1, hs.2⟩
      have hlog : HasDerivAt (fun u : ℝ => Real.log ‖γ u‖)
          ((d / γ s).re) s := by
        simpa [γ] using segment_log_norm_deriv (a := a) (d := d) (τ := s)
          (by simpa [γ] using h0γ s (Ioo_subset_Icc_self hs01))
      have hlin : HasDerivAt (fun u : ℝ => c₀ * u) c₀ s := by
        simpa [mul_comm] using (hasDerivAt_id s).const_mul c₀
      change HasDerivAt (fun u : ℝ => c₀ * u + κ * Real.log ‖γ u‖)
        (c₀ + κ * (d / γ s).re) s
      exact hlin.add (hlog.const_mul κ)
    have hMFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.2
      (hMCont.mono (Icc_subset_Icc_left hτ.1)) hMDeriv hMInt
    have hMdiff : M 1 - M τ =
        c₀ * (1 - τ) + κ * (Real.log ‖b‖ - Real.log ‖γ τ‖) := by
      dsimp [M]
      rw [hγ1]
      ring
    have hPoint (s : ℝ) (hs : s ∈ Icc τ 1) : M' s ≤ (G s).re := by
      have hs01 : s ∈ Icc (0 : ℝ) 1 :=
        ⟨hτ.1.trans hs.1, hs.2⟩
      have hDamp := segment_damping_lower hdir hslope (hZ s hs01)
      have hPower : (((κ : ℂ) * (γ s)⁻¹) * d).re =
          κ * (d / γ s).re := by
        calc
          (((κ : ℂ) * (γ s)⁻¹) * d).re = (((κ : ℂ) / γ s) * d).re := by
            rw [div_eq_mul_inv]
          _ = κ * (d / γ s).re := segment_power_re (h0γ s hs01)
      calc
        M' s = c₀ + κ * (d / γ s).re := rfl
        _ ≤ ((Δ : ℂ) * (1 + Z (γ s)) * d).re + κ * (d / γ s).re :=
          add_le_add hDamp le_rfl
        _ = (G s).re := by
          dsimp [G, c]
          rw [add_mul, Complex.add_re, hPower]
    have hmono := intervalIntegral.integral_mono_on hτ.2 hMInt hGReInt hPoint
    have hAlower : M 1 - M τ ≤ (A 1).re - (A τ).re := by
      calc
        M 1 - M τ = ∫ s in τ..1, M' s := hMFTC.symm
        _ ≤ ∫ s in τ..1, (G s).re := hmono
        _ = (A 1).re - (A τ).re := hAFTC
    rw [hMdiff] at hAlower
    have hExpArg : (A τ - A 1).re ≤
        -(c₀ * (1 - τ) + κ * (Real.log ‖b‖ - Real.log ‖γ τ‖)) := by
      rw [Complex.sub_re]
      linarith
    have hnormb : 0 < ‖b‖ := by
      rw [← hγ1]
      exact norm_pos_iff.mpr (h0γ 1 (by norm_num))
    have hnormτ : 0 < ‖γ τ‖ := norm_pos_iff.mpr (h0γ τ hτ)
    have hweight : Real.rpow ‖b‖ κ *
        Real.exp (-(c₀ * (1 - τ) + κ * (Real.log ‖b‖ - Real.log ‖γ τ‖))) =
        Real.exp (-c₀ * (1 - τ)) * Real.rpow ‖γ τ‖ κ := by
      change ‖b‖ ^ κ *
          Real.exp (-(c₀ * (1 - τ) + κ * (Real.log ‖b‖ - Real.log ‖γ τ‖))) =
        Real.exp (-c₀ * (1 - τ)) * ‖γ τ‖ ^ κ
      calc
        _ = Real.exp (Real.log ‖b‖ * κ -
            (c₀ * (1 - τ) + κ * (Real.log ‖b‖ - Real.log ‖γ τ‖))) := by
          rw [Real.rpow_def_of_pos hnormb κ, ← Real.exp_add]
          congr 1 <;> ring
        _ = Real.exp (-c₀ * (1 - τ) + Real.log ‖γ τ‖ * κ) := by
          congr 1
          ring
        _ = _ := by
          rw [Real.rpow_def_of_pos hnormτ κ, ← Real.exp_add]
    calc
      Real.rpow ‖b‖ κ * Real.exp ((A τ - A 1).re) ≤
          Real.rpow ‖b‖ κ * Real.exp (-(c₀ * (1 - τ) +
            κ * (Real.log ‖b‖ - Real.log ‖γ τ‖))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExpArg)
          (le_of_lt (Real.rpow_pos_of_pos hnormb κ))
      _ = Real.exp (-c₀ * (1 - τ)) * Real.rpow ‖γ τ‖ κ := hweight
  have hA0 : A 0 = 0 := by simp [A]
  have hnormb : 0 < ‖b‖ := by
    rw [← hγ1]
    exact norm_pos_iff.mpr (h0γ 1 (by norm_num))
  have hRpowBPos : 0 < Real.rpow ‖b‖ κ := by
    rw [Real.rpow_eq_pow]
    exact Real.rpow_pos_of_pos hnormb κ
  have hKernel0 : Real.rpow ‖b‖ κ * Real.exp ((A 0 - A 1).re) ≤
      Real.exp (-c₀) * Real.rpow ‖a‖ κ := by
    simpa [hγ0, hA0] using hKernel 0 (by norm_num)
  have hStart : Real.rpow ‖b‖ κ * ‖Complex.exp (-A 1) * e a‖ ≤
      Real.exp (-c₀) * (Real.rpow ‖a‖ κ * ‖e a‖) := by
    have hnormStart : ‖Complex.exp (-A 1) * e a‖ =
        Real.exp ((A 0 - A 1).re) * ‖e a‖ := by
      simp [norm_mul, Complex.norm_exp, hA0]
    calc
      Real.rpow ‖b‖ κ * ‖Complex.exp (-A 1) * e a‖ =
          (Real.rpow ‖b‖ κ * Real.exp ((A 0 - A 1).re)) * ‖e a‖ := by
            rw [hnormStart]
            ring
      _ ≤ (Real.exp (-c₀) * Real.rpow ‖a‖ κ) * ‖e a‖ :=
          mul_le_mul_of_nonneg_right hKernel0 (norm_nonneg _)
      _ = Real.exp (-c₀) * (Real.rpow ‖a‖ κ * ‖e a‖) := by ring
  have hEqVariation : e b * Complex.exp (A 1) =
      e a + ∫ τ in (0 : ℝ)..1, S τ := by
    calc
      e b * Complex.exp (A 1) =
          (e b * Complex.exp (A 1) - e a) + e a := by ring
      _ = (∫ τ in (0 : ℝ)..1, S τ) + e a := by rw [← hFTCend]
      _ = e a + ∫ τ in (0 : ℝ)..1, S τ := by ring
  have hExpInverse : Complex.exp (-A 1) * Complex.exp (A 1) = 1 := by
    rw [← Complex.exp_add]
    simp
  let K : ℝ → ℂ := fun τ => Complex.exp (A τ - A 1) * F (γ τ) * d
  have hVariation : e b = Complex.exp (-A 1) * e a +
      ∫ τ in (0 : ℝ)..1, K τ := by
    calc
      e b = Complex.exp (-A 1) * (e b * Complex.exp (A 1)) := by
        calc
          e b = e b * 1 := by simp
          _ = e b * (Complex.exp (-A 1) * Complex.exp (A 1)) := by rw [hExpInverse, mul_one]
          _ = Complex.exp (-A 1) * (e b * Complex.exp (A 1)) := by ring
      _ = Complex.exp (-A 1) * e a +
          Complex.exp (-A 1) * (∫ τ in (0 : ℝ)..1, S τ) := by rw [hEqVariation, mul_add]
      _ = Complex.exp (-A 1) * e a +
          ∫ τ in (0 : ℝ)..1, Complex.exp (-A 1) * S τ := by
        rw [← intervalIntegral.integral_const_mul]
      _ = Complex.exp (-A 1) * e a + ∫ τ in (0 : ℝ)..1, K τ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro τ _
        dsimp [K, S]
        calc
          Complex.exp (-A 1) * (F (γ τ) * d * Complex.exp (A τ)) =
              (Complex.exp (-A 1) * Complex.exp (A τ)) * F (γ τ) * d := by ring
          _ = Complex.exp (A τ - A 1) * F (γ τ) * d := by
            rw [← Complex.exp_add]
            congr 1
            ring
  have hJCont : ContinuousOn (fun τ : ℝ =>
      Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) (Icc 0 1) := by
    have hExpCont : ContinuousOn (fun τ : ℝ => Real.exp ((A τ - A 1).re))
        (Icc 0 1) := by
      exact Real.continuous_exp.comp_continuousOn
        (Complex.continuous_re.comp_continuousOn (hACont.sub continuousOn_const))
    exact hExpCont.mul (continuous_norm.comp_continuousOn hFc')
  have hJBoundInt : IntervalIntegrable (fun τ : ℝ => ‖d‖ *
      (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖)) volume 0 1 :=
    (continuousOn_const.mul hJCont).intervalIntegrable_of_Icc zero_le_one
  have hJBoundEval : (∫ τ in (0 : ℝ)..1, ‖d‖ *
      (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖)) = ‖d‖ *
        ∫ τ in (0 : ℝ)..1, Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖ := by
    exact intervalIntegral.integral_const_mul ‖d‖ _
  have hKInt : IntervalIntegrable K volume 0 1 := by
    have hKCont : ContinuousOn K (Icc 0 1) := by
      dsimp [K]
      exact (Complex.continuous_exp.comp_continuousOn
        (hACont.sub continuousOn_const)).mul hFc' |>.mul continuousOn_const
    exact hKCont.intervalIntegrable_of_Icc zero_le_one
  have hKNormPoint (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      ‖K τ‖ ≤ ‖d‖ * (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) := by
    calc
      ‖K τ‖ = Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖ * ‖d‖ := by
        simp [K, Complex.norm_exp]
      _ = ‖d‖ * (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) := by ring
      _ ≤ ‖d‖ * (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) := le_rfl
  have hKNormAe : ∀ᵐ τ, τ ∈ Ioc (0 : ℝ) 1 →
      ‖K τ‖ ≤ ‖d‖ * (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) := by
    apply Filter.Eventually.of_forall
    intro τ hτ
    exact hKNormPoint τ (Ioc_subset_Icc_self hτ)
  have hNormK : ‖∫ τ in (0 : ℝ)..1, K τ‖ ≤ ‖d‖ *
      ∫ τ in (0 : ℝ)..1, Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖ := by
    calc
      ‖∫ τ in (0 : ℝ)..1, K τ‖ ≤
          ∫ τ in (0 : ℝ)..1, ‖d‖ *
            (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) :=
        intervalIntegral.norm_integral_le_of_norm_le zero_le_one hKNormAe hJBoundInt
      _ = ‖d‖ * ∫ τ in (0 : ℝ)..1,
          Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖ := hJBoundEval
  have hPowExpCont : ContinuousOn (fun τ : ℝ =>
      Real.exp (Real.log ‖γ τ‖ * κ)) (Icc 0 1) := by
    exact Real.continuous_exp.comp_continuousOn (hLogNormCont.mul continuousOn_const)
  have hDampCont : ContinuousOn (fun τ : ℝ =>
      Real.exp (-c₀ * (1 - τ))) (Icc 0 1) := by fun_prop
  have hTargetCont : ContinuousOn (fun τ : ℝ => Real.exp (-c₀ * (1 - τ)) *
      (Real.exp (Real.log ‖γ τ‖ * κ) * ‖F (γ τ)‖)) (Icc 0 1) :=
    hDampCont.mul (hPowExpCont.mul (continuous_norm.comp_continuousOn hFc'))
  have hLeftSourceInt : IntervalIntegrable (fun τ : ℝ => Real.rpow ‖b‖ κ *
      (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖)) volume 0 1 :=
    (continuousOn_const.mul hJCont).intervalIntegrable_of_Icc zero_le_one
  have hTargetInt : IntervalIntegrable (fun τ : ℝ => Real.exp (-c₀ * (1 - τ)) *
      (Real.exp (Real.log ‖γ τ‖ * κ) * ‖F (γ τ)‖)) volume 0 1 :=
    hTargetCont.intervalIntegrable_of_Icc zero_le_one
  have hWeightedPoint (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
      Real.rpow ‖b‖ κ * (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) ≤
        Real.exp (-c₀ * (1 - τ)) *
          (Real.exp (Real.log ‖γ τ‖ * κ) * ‖F (γ τ)‖) := by
    have hmul := mul_le_mul_of_nonneg_right (hKernel τ hτ)
      (norm_nonneg (F (γ τ)))
    calc
      Real.rpow ‖b‖ κ * (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) =
          (Real.rpow ‖b‖ κ * Real.exp ((A τ - A 1).re)) * ‖F (γ τ)‖ := by ring
      _ ≤ (Real.exp (-c₀ * (1 - τ)) * Real.rpow ‖γ τ‖ κ) *
          ‖F (γ τ)‖ := hmul
      _ = Real.exp (-c₀ * (1 - τ)) *
          (Real.exp (Real.log ‖γ τ‖ * κ) * ‖F (γ τ)‖) := by
        rw [Real.rpow_eq_pow ‖γ τ‖ κ,
          Real.rpow_def_of_pos (norm_pos_iff.mpr (h0γ τ hτ)) κ]
        ring
  have hIntWeighted := intervalIntegral.integral_mono_on zero_le_one
    hLeftSourceInt hTargetInt hWeightedPoint
  have hSourceBound : Real.rpow ‖b‖ κ *
      ‖∫ τ in (0 : ℝ)..1, K τ‖ ≤ ‖d‖ *
        ∫ τ in (0 : ℝ)..1, Real.exp (-c₀ * (1 - τ)) *
          (Real.exp (Real.log ‖γ τ‖ * κ) * ‖F (γ τ)‖) := by
    calc
      Real.rpow ‖b‖ κ * ‖∫ τ in (0 : ℝ)..1, K τ‖ ≤
          Real.rpow ‖b‖ κ * (‖d‖ *
            ∫ τ in (0 : ℝ)..1, Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) :=
        mul_le_mul_of_nonneg_left hNormK
          hRpowBPos.le
      _ = ‖d‖ * (Real.rpow ‖b‖ κ *
          ∫ τ in (0 : ℝ)..1, Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) := by ring
      _ = ‖d‖ * ∫ τ in (0 : ℝ)..1,
          Real.rpow ‖b‖ κ * (Real.exp ((A τ - A 1).re) * ‖F (γ τ)‖) := by
        rw [← intervalIntegral.integral_const_mul]
      _ ≤ ‖d‖ * ∫ τ in (0 : ℝ)..1, Real.exp (-c₀ * (1 - τ)) *
          (Real.exp (Real.log ‖γ τ‖ * κ) * ‖F (γ τ)‖) :=
        mul_le_mul_of_nonneg_left hIntWeighted (norm_nonneg _)
  have hVarNorm : ‖e b‖ ≤ ‖Complex.exp (-A 1) * e a‖ +
      ‖∫ τ in (0 : ℝ)..1, K τ‖ := by
    rw [hVariation]
    exact norm_add_le _ _
  have hbweight : 0 ≤ Real.rpow ‖b‖ κ :=
    hRpowBPos.le
  have hTargetIntEq :
      (∫ τ in (0 : ℝ)..1, Real.exp (-c₀ * (1 - τ)) *
          (Real.exp (Real.log ‖γ τ‖ * κ) * ‖F (γ τ)‖)) =
      (∫ τ in (0 : ℝ)..1, Real.exp (-c₀ * (1 - τ)) *
          (Real.rpow ‖γ τ‖ κ * ‖F (γ τ)‖)) := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := by
      simpa [uIcc_of_le zero_le_one] using hτ
    change Real.exp (-c₀ * (1 - τ)) *
        (Real.exp (Real.log ‖γ τ‖ * κ) * ‖F (γ τ)‖) =
      Real.exp (-c₀ * (1 - τ)) * (Real.rpow ‖γ τ‖ κ * ‖F (γ τ)‖)
    rw [Real.rpow_eq_pow ‖γ τ‖ κ,
      Real.rpow_def_of_pos (norm_pos_iff.mpr (h0γ τ hτ')) κ]
  calc
    Real.rpow ‖b‖ κ * ‖e b‖ ≤ Real.rpow ‖b‖ κ *
        (‖Complex.exp (-A 1) * e a‖ + ‖∫ τ in (0 : ℝ)..1, K τ‖) :=
      mul_le_mul_of_nonneg_left hVarNorm hbweight
    _ = Real.rpow ‖b‖ κ * ‖Complex.exp (-A 1) * e a‖ +
        Real.rpow ‖b‖ κ * ‖∫ τ in (0 : ℝ)..1, K τ‖ := by ring
    _ ≤ Real.exp (-c₀) * (Real.rpow ‖a‖ κ * ‖e a‖) +
        ‖d‖ * ∫ τ in (0 : ℝ)..1, Real.exp (-c₀ * (1 - τ)) *
          (Real.exp (Real.log ‖γ τ‖ * κ) * ‖F (γ τ)‖) :=
      add_le_add hStart hSourceBound
    _ = Real.exp (-c₀) * (Real.rpow ‖a‖ κ * ‖e a‖) +
        ‖d‖ * ∫ τ in (0 : ℝ)..1, Real.exp (-c₀ * (1 - τ)) *
          (Real.rpow ‖γ τ‖ κ * ‖F (γ τ)‖) := by rw [hTargetIntEq]
    _ = _ := by simpa [d, γ, c₀]

end Hilbert16.AdditiveB
