import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Pointwise
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Side
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# The vertical derivative of the side barrier

Along a signed vertical line, the real part of the side barrier has an
explicit derivative. Between the levels `ε/(2Λ)` and the vertical direction
the own term dominates it, so the barrier is strictly decreasing there and has
a unique zero.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The vertical derivative of a slice. -/
def dlg (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) : ℂ :=
  fderiv ℝ (L.logarithm i) (atHeight σ u s) (Complex.I * (lateralSign σ : ℂ))

theorem scale_hasDerivAt (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) :
    HasDerivAt (fun t => L.scale i (atHeight σ u t))
      (Complex.exp (lg L σ i u s) * dlg L σ i u s) s :=
  (lg_hasDerivAt L σ i hz).cexp

/-- The derivative of the side barrier along a signed vertical line. -/
theorem barrier_hasDerivAt (L : BandDetermination P) (σ : Bool) (j : Fin m) (w K : ℝ)
    {u s : ℝ} (hz : atHeight σ u s ∈ L.domain) (hslit : lg L σ j u s ∈ Complex.slitPlane) :
    HasDerivAt (fun t => (L.barrier j w K (atHeight σ u t)).re)
      ((Complex.exp (lg L σ j u s) * dlg L σ j u s).re -
        w * ∑ i ∈ Finset.univ.filter (j < ·),
          (Complex.exp (lg L σ i u s) * dlg L σ i u s).re -
        (margin L j K (atHeight σ u s) * dlg L σ j u s *
          (1 - (K : ℂ) / lg L σ j u s)).re) s := by
  have hZ := scale_hasDerivAt L σ j hz
  have hsum := HasDerivAt.fun_sum (u := Finset.univ.filter (j < ·))
    (A := fun i t => L.scale i (atHeight σ u t))
    (fun i _ => scale_hasDerivAt L σ i hz)
  have hlog : HasDerivAt (fun t => Complex.log (lg L σ j u t))
      (dlg L σ j u s / lg L σ j u s) s :=
    (lg_hasDerivAt L σ j hz).clog_real hslit
  have hE : HasDerivAt (fun t => Complex.exp ((K : ℂ) * Complex.log (lg L σ j u t)))
      (Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) *
        ((K : ℂ) * (dlg L σ j u s / lg L σ j u s))) s :=
    (hlog.const_mul (K : ℂ)).cexp
  have hEne : Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) ≠ 0 := Complex.exp_ne_zero _
  have hM := hZ.fun_div hE hEne
  have hB := (hZ.sub (hsum.const_mul (w : ℂ))).sub hM
  have hB' : HasDerivAt (fun t => L.barrier j w K (atHeight σ u t))
      (Complex.exp (lg L σ j u s) * dlg L σ j u s - (w : ℂ) * ∑ i ∈ Finset.univ.filter (j < ·),
          Complex.exp (lg L σ i u s) * dlg L σ i u s -
        (Complex.exp (lg L σ j u s) * dlg L σ j u s *
            Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) -
          L.scale j (atHeight σ u s) * (Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) *
            ((K : ℂ) * (dlg L σ j u s / lg L σ j u s)))) /
          Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) ^ 2) s := by
    convert hB using 1
    funext t; rfl
  have hRe := HasFDerivAt.comp_hasDerivAt s Complex.reCLM.hasFDerivAt hB'
  convert hRe using 1
  have hL0 : lg L σ j u s ≠ 0 := Complex.slitPlane_ne_zero hslit
  · funext t; rfl
  · rw [Complex.reCLM_apply]
    have hQ : (Complex.exp (lg L σ j u s) * dlg L σ j u s *
          Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) -
        L.scale j (atHeight σ u s) * (Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) *
          ((K : ℂ) * (dlg L σ j u s / lg L σ j u s)))) /
        Complex.exp ((K : ℂ) * Complex.log (lg L σ j u s)) ^ 2 =
        margin L j K (atHeight σ u s) * dlg L σ j u s * (1 - (K : ℂ) / lg L σ j u s) := by
      rw [margin, show L.scale j (atHeight σ u s) = Complex.exp (lg L σ j u s) from rfl,
        show L.logarithm j (atHeight σ u s) = lg L σ j u s from rfl]
      field_simp
    rw [hQ, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]

/-- Real part of `exp L · L'` in terms of the signed phase. -/
theorem re_exp_mul (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) (d : ℂ) :
    (Complex.exp (lg L σ i u s) * d).re = Real.exp (rl L σ i u s) *
      (Real.cos (th L σ i u s) * d.re - Real.sin (th L σ i u s) * (lateralSign σ * d.im)) := by
  rw [lg_eq, Complex.exp_add, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_exp,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_assoc, Complex.re_ofReal_mul]
  congr 1
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.mul_im,
    Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im]
  cases σ <;> simp [lateralSign, Real.cos_neg, Real.sin_neg] <;> ring

theorem dlg_eq_smul (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    dlg L σ i u s = (lateralSign σ) • fderiv ℝ (L.logarithm i) (atHeight σ u s) Complex.I := by
  rw [dlg, show Complex.I * (lateralSign σ : ℂ) = (lateralSign σ) • Complex.I by
    rw [Complex.real_smul, mul_comm], map_smul]

/-- The signed imaginary part of the slice derivative is the phase speed. -/
theorem signed_im_dlg (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) :
    lateralSign σ * (dlg L σ i u s).im =
      fderiv ℝ (fun w => (L.logarithm i w).im) (atHeight σ u s) Complex.I := by
  have hd := logarithm_differentiableAt L i hz
  have hg : HasFDerivAt (fun w => (L.logarithm i w).im)
      (Complex.imCLM.comp (fderiv ℝ (L.logarithm i) (atHeight σ u s))) (atHeight σ u s) :=
    Complex.imCLM.hasFDerivAt.comp _ hd.hasFDerivAt
  rw [hg.fderiv, dlg_eq_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, ← mul_assoc, lateralSign_sq, one_mul]
  rfl

variable {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

theorem norm_dlg_le (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (σ : Bool) {j i : Fin m} (hji : j ≤ i)
    {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) :
    ‖dlg (D σ j) σ i u s‖ ≤ C * P.referenceLog i u * plg Pw (P.referenceLog i u) := by
  have hr := in_range hR hw hs
  have hmem := mem_det H σ j hR.start_lt hr
  rw [dlg, norm_deriv_lg (D σ j) σ i hmem]
  have h := H.vertical_jets σ j i 1 _ hji le_rfl (by norm_num)
    ((mem_angularRange_atHeight σ).2 ⟨hR.start_lt, hr⟩)
  simp only [atHeight_re, atHeight_im, realJet, Function.iterate_one] at h
  refine le_trans h ?_
  have hf : 1 ≤ P.referenceLog i u := by have := hR.f_ge i; linarith
  have h1 := plg_mono_pow (x := P.referenceLog i u) hP hf
  have h0 : 0 ≤ (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := by
    have := Real.log_nonneg hf; positivity
  apply mul_le_mul (mul_le_mul_of_nonneg_right hC (by linarith)) h1 h0
  have := H.constant_positive; nlinarith

theorem signed_im_dlg_close (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j ≤ i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) :
    |lateralSign σ * (dlg (D σ j) σ i u s).im - P.rate i u| ≤ H.error.value u * P.rate i u := by
  have hr := in_range hR hw hs
  have hmem := mem_det H σ j hR.start_lt hr
  rw [signed_im_dlg (D σ j) σ i hmem]
  have h := H.angular_speed σ j i _ hji ((mem_angularRange_atHeight σ).2 ⟨hR.start_lt, hr⟩)
  rwa [atHeight_re] at h

/-- `C f polylog f` is at most `f²/4000` in the regime. -/
theorem M_le (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C) (hwt : 2 ≤ w)
    (hεh : εmin ≤ 1 / 2) (i : Fin m) :
    C * P.referenceLog i u * plg Pw (P.referenceLog i u) ≤ P.referenceLog i u ^ 2 / 4000 := by
  have hQ := (hR.big i).2.1
  have hf := hR.f_ge i
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos i
  have hpl := one_le_plg (Pw := Pw) (show (1 : ℝ) ≤ P.referenceLog i u by linarith)
  have hCp : 0 ≤ C * plg Pw (P.referenceLog i u) := by nlinarith [H.constant_positive]
  have h2 : 2000 * (C * plg Pw (P.referenceLog i u)) ≤
      1000 * (m : ℝ) * w * (C * plg Pw (P.referenceLog i u)) := by
    have : (2000 : ℝ) ≤ 1000 * m * w := by nlinarith
    nlinarith
  have h3 : C * plg Pw (P.referenceLog i u) ≤ P.referenceLog i u / 4000 := by nlinarith
  nlinarith

theorem rate_sq_ge (hR : Regime H C Pw w εmin u) (j : Fin m) :
    P.referenceLog j u ^ 2 ≤ 4 * P.rate j u ^ 2 := by
  have h := hR.rate_lower j; have := hR.f_ge j
  nlinarith

/-- The own term of the derivative is strongly negative near the vertical. -/
theorem own_deriv_le (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : 4 * ε * εmin ≤ 1)
    (_hεh : εmin ≤ 1 / 2) (σ : Bool) (j : Fin m) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hs0 : 0 ≤ s) (hθ : th (D σ j) σ j u s ≤ Real.pi / 2) (hε0 : 0 ≤ ε)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ ε / (2 * P.rate j u)) :
    (Complex.exp (lg (D σ j) σ j u s) * dlg (D σ j) σ j u s).re ≤
      -(19 / 20) * (Real.exp (P.referenceLog j u) * P.rate j u) := by
  rw [re_exp_mul]
  set θ := th (D σ j) σ j u s
  set d := dlg (D σ j) σ j u s
  have hΛ := hR.rate_pos' j
  have hθ0 := (later_phase hR hw σ (le_refl j) hs hs0).1
  have hc0 : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ
  have hΛ50 : 50 ≤ P.rate j u := by have := hR.rate_lower j; have := hR.f_ge j; linarith
  have small := hR.join_le_rate hC hP hwt hε2 j
  have hc1 : ε / (2 * P.rate j u) ≤ 1 / 10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hsin := sin_near_vertical hθ0 hθ (by positivity) hcos hc1
  have hspeed := abs_le.1 (signed_im_dlg_close hR hw σ (le_refl j) hs)
  have he := hR.err
  have hsp : P.rate j u * (99 / 100) ≤ lateralSign σ * d.im := by
    nlinarith [hspeed.1, H.error.nonnegative u]
  have hM := norm_dlg_le hR hC hP hw σ (le_refl j) hs
  have hsq := rate_sq_ge hR j
  have positive := hR.εmin_pos hC hP hwt j
  have hdre : d.re ≤ εmin * P.rate j u ^ 2 / 500 := by
    have h := Complex.re_le_norm d
    have hf := hR.f_ge j
    have h1 := mul_le_mul_of_nonneg_right (hR.plg_le hC hP hwt j) (show 0 ≤ P.referenceLog j u by linarith)
    have h2 := mul_le_mul_of_nonneg_left hsq positive.le
    linarith
  have hcd : Real.cos θ * d.re ≤ P.rate j u / 4000 := by
    rcases le_or_gt d.re 0 with h | h
    · nlinarith
    · calc Real.cos θ * d.re ≤ ε / (2 * P.rate j u) * (εmin * P.rate j u ^ 2 / 500) :=
            mul_le_mul hcos hdre h.le (by positivity)
        _ = 4 * ε * εmin * P.rate j u / 4000 := by field_simp; ring
        _ ≤ P.rate j u / 4000 := by
            have := mul_le_mul_of_nonneg_right hε2 hΛ.le
            linarith
  have hin : Real.cos θ * d.re - Real.sin θ * (lateralSign σ * d.im) ≤
      -(97 / 100) * P.rate j u := by
    have : (99 / 100) * (P.rate j u * (99 / 100)) ≤ Real.sin θ * (lateralSign σ * d.im) :=
      mul_le_mul hsin hsp (by positivity) (by linarith [Real.sin_le_one θ])
    nlinarith
  have hρ := (rl_bounds hR hw σ (le_refl j) hs).1
  have hexp : Real.exp (P.referenceLog j u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ j u s) := by
    calc Real.exp (P.referenceLog j u) * (49 / 50)
        ≤ Real.exp (P.referenceLog j u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog j u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ
  have hX := Real.exp_pos (P.referenceLog j u)
  have hneg : -(97 / 100) * P.rate j u ≤ 0 := by nlinarith
  calc Real.exp (rl (D σ j) σ j u s) * (Real.cos θ * d.re - Real.sin θ * (lateralSign σ * d.im))
      ≤ Real.exp (rl (D σ j) σ j u s) * (-(97 / 100) * P.rate j u) :=
        mul_le_mul_of_nonneg_left hin (Real.exp_pos _).le
    _ ≤ Real.exp (P.referenceLog j u) * (49 / 50) * (-(97 / 100) * P.rate j u) :=
        mul_le_mul_of_nonpos_right hexp hneg
    _ ≤ -(19 / 20) * (Real.exp (P.referenceLog j u) * P.rate j u) := by nlinarith


end Hilbert16.PackageProofs.RetainedContours
