import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.RealDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# Band logarithms on signed vertical lines

For a band determination, a sign and a real part `u`, we follow the band
logarithms along the signed height `s`, at the point `atHeight sign u s`.
The angular estimates of a finite request become estimates for the signed
phases `θᵢ = lateralSign · Im Lᵢ` and the real parts `Re Lᵢ`.
-/

noncomputable section

namespace Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-! ### The signed point -/

@[simp] theorem atHeight_re (σ : Bool) (u s : ℝ) : (atHeight σ u s).re = u := by
  simp [atHeight]

@[simp] theorem atHeight_im (σ : Bool) (u s : ℝ) :
    (atHeight σ u s).im = lateralSign σ * s := by
  simp [atHeight]

theorem lateralSign_sq (σ : Bool) : lateralSign σ * lateralSign σ = 1 := by
  cases σ <;> simp [lateralSign]

theorem abs_lateralSign (σ : Bool) : |lateralSign σ| = 1 := by
  cases σ <;> simp [lateralSign]

theorem abs_atHeight_im (σ : Bool) (u s : ℝ) : |(atHeight σ u s).im| = |s| := by
  rw [atHeight_im, abs_mul, abs_lateralSign, one_mul]

theorem signedHeight_atHeight (σ : Bool) (u s : ℝ) :
    signedHeight σ (atHeight σ u s) = s := by
  rw [signedHeight, atHeight_im, ← mul_assoc, lateralSign_sq, one_mul]

/-- Every point is the signed point of its real part and signed height. -/
theorem atHeight_signedHeight (σ : Bool) (z : ℂ) :
    atHeight σ z.re (signedHeight σ z) = z := by
  apply Complex.ext
  · simp
  · rw [atHeight_im, signedHeight, ← mul_assoc, lateralSign_sq, one_mul]

theorem atHeight_eq (σ : Bool) (u t : ℝ) :
    atHeight σ u t = (u : ℂ) + (Complex.I * (lateralSign σ : ℂ)) * (t : ℂ) := by
  simp only [atHeight]; ring

theorem hasDerivAt_ofReal (s : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := by
  simpa using HasDerivAt.ofReal_comp (hasDerivAt_id s)

theorem hasDerivAt_atHeight (σ : Bool) (u s : ℝ) :
    HasDerivAt (fun t : ℝ => atHeight σ u t) (Complex.I * (lateralSign σ : ℂ)) s := by
  have h := HasDerivAt.const_add (u : ℂ)
    (HasDerivAt.const_mul (Complex.I * (lateralSign σ : ℂ)) (hasDerivAt_ofReal s))
  simp only [mul_one] at h
  convert h using 1
  funext t; exact atHeight_eq σ u t

theorem continuous_atHeight (σ : Bool) :
    Continuous (fun p : ℝ × ℝ => atHeight σ p.1 p.2) := by
  unfold atHeight
  fun_prop

theorem mem_angularRange_atHeight {j : Fin m} {width start u s : ℝ} (σ : Bool) :
    atHeight σ u s ∈ angularRange P j width start ↔
      start < u ∧ |s| < width / P.rate j u := by
  simp only [angularRange, Set.mem_setOf_eq, atHeight_re, abs_atHeight_im]

/-! ### Slices of a band determination -/

/-- A band logarithm along the signed height. -/
def lg (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) : ℂ :=
  L.logarithm i (atHeight σ u s)

/-- The signed phase of a band logarithm. -/
def th (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) : ℝ :=
  lateralSign σ * (lg L σ i u s).im

/-- The real part of a band logarithm. -/
def rl (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) : ℝ :=
  (lg L σ i u s).re

/-- The vertical-line parametrization used by the vertical jet bounds. -/
def vline (L : BandDetermination P) (i : Fin m) (u : ℝ) (v : ℝ) : ℂ :=
  L.logarithm i ((u : ℂ) + Complex.I * v)

theorem lg_eq_vline (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    lg L σ i u s = vline L i u (lateralSign σ * s) := by
  simp [lg, vline, atHeight]

theorem lg_eq (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    lg L σ i u s = (rl L σ i u s : ℂ) + Complex.I * ((lateralSign σ * th L σ i u s : ℝ) : ℂ) := by
  have h : lateralSign σ * th L σ i u s = (lg L σ i u s).im := by
    rw [th, ← mul_assoc, lateralSign_sq, one_mul]
  rw [h, rl]
  apply Complex.ext <;> simp

theorem exp_lg_re (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    (Complex.exp (lg L σ i u s)).re = Real.exp (rl L σ i u s) * Real.cos (th L σ i u s) := by
  rw [Complex.exp_re]
  congr 1
  have h : (lg L σ i u s).im = lateralSign σ * th L σ i u s := by
    rw [th, ← mul_assoc, lateralSign_sq, one_mul]
  rw [h]
  cases σ <;> simp [lateralSign]

theorem norm_exp_lg (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    ‖Complex.exp (lg L σ i u s)‖ = Real.exp (rl L σ i u s) := by
  rw [Complex.norm_exp]; rfl

/-! ### Smoothness on the domain -/

theorem logarithm_differentiableAt (L : BandDetermination P) (i : Fin m) {z : ℂ}
    (hz : z ∈ L.domain) : DifferentiableAt ℝ (L.logarithm i) z :=
  ((L.logarithm_smooth i).differentiableOn (by simp) z hz).differentiableAt
    (L.domain_open.mem_nhds hz)

theorem logarithm_continuousAt (L : BandDetermination P) (i : Fin m) {z : ℂ}
    (hz : z ∈ L.domain) : ContinuousAt (L.logarithm i) z :=
  (logarithm_differentiableAt L i hz).continuousAt

theorem lg_continuousAt₂ (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) :
    ContinuousAt (fun p : ℝ × ℝ => lg L σ i p.1 p.2) (u, s) :=
  ContinuousAt.comp (f := fun p : ℝ × ℝ => atHeight σ p.1 p.2)
    (logarithm_continuousAt L i hz) (continuous_atHeight σ).continuousAt

theorem th_continuousAt₂ (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) :
    ContinuousAt (fun p : ℝ × ℝ => th L σ i p.1 p.2) (u, s) :=
  continuousAt_const.mul (Complex.continuous_im.continuousAt.comp (lg_continuousAt₂ L σ i hz))

theorem lg_hasDerivAt (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) :
    HasDerivAt (lg L σ i u)
      (fderiv ℝ (L.logarithm i) (atHeight σ u s) (Complex.I * (lateralSign σ : ℂ))) s :=
  HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => atHeight σ u t) s
    (logarithm_differentiableAt L i hz).hasFDerivAt (hasDerivAt_atHeight σ u s)

theorem lg_continuousAt (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) : ContinuousAt (lg L σ i u) s :=
  (lg_hasDerivAt L σ i hz).continuousAt

/-- The derivative of the signed phase is the vertical derivative of `Im L`. -/
theorem th_hasDerivAt (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) :
    HasDerivAt (th L σ i u)
      (fderiv ℝ (fun w => (L.logarithm i w).im) (atHeight σ u s) Complex.I) s := by
  have hd := logarithm_differentiableAt L i hz
  have hg : HasFDerivAt (fun w => (L.logarithm i w).im)
      (Complex.imCLM.comp (fderiv ℝ (L.logarithm i) (atHeight σ u s))) (atHeight σ u s) :=
    Complex.imCLM.hasFDerivAt.comp _ hd.hasFDerivAt
  have hc := HasDerivAt.const_mul (lateralSign σ)
    (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => atHeight σ u t) s hg
      (hasDerivAt_atHeight σ u s))
  rw [hg.fderiv]
  have hlin : Complex.I * (lateralSign σ : ℂ) = (lateralSign σ) • Complex.I := by
    rw [Complex.real_smul, mul_comm]
  rw [hlin, ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, lateralSign_sq,
    one_mul] at hc
  exact hc

/-- The derivative of the slice is a signed vertical derivative. -/
theorem norm_deriv_lg (L : BandDetermination P) (σ : Bool) (i : Fin m) {u s : ℝ}
    (hz : atHeight σ u s ∈ L.domain) :
    ‖fderiv ℝ (L.logarithm i) (atHeight σ u s) (Complex.I * (lateralSign σ : ℂ))‖ =
      ‖deriv (vline L i u) (lateralSign σ * s)‖ := by
  have hd := logarithm_differentiableAt L i hz
  have hline : HasDerivAt (fun v : ℝ => (u : ℂ) + Complex.I * (v : ℂ)) Complex.I
      (lateralSign σ * s) := by
    have h := HasDerivAt.const_add (u : ℂ)
      (HasDerivAt.const_mul Complex.I (hasDerivAt_ofReal (lateralSign σ * s)))
    simpa using h
  have hpt : (u : ℂ) + Complex.I * ((lateralSign σ * s : ℝ) : ℂ) = atHeight σ u s := by
    rw [atHeight_eq]; push_cast; ring
  have hv : HasDerivAt (vline L i u) (fderiv ℝ (L.logarithm i) (atHeight σ u s) Complex.I)
      (lateralSign σ * s) := by
    rw [← hpt] at hd
    have := HasFDerivAt.comp_hasDerivAt (f := fun v : ℝ => (u : ℂ) + Complex.I * (v : ℂ))
      (lateralSign σ * s) hd.hasFDerivAt hline
    rw [hpt] at this
    exact this
  rw [hv.deriv]
  have hlin : Complex.I * (lateralSign σ : ℂ) = (lateralSign σ) • Complex.I := by
    rw [Complex.real_smul, mul_comm]
  rw [hlin, map_smul, norm_smul, Real.norm_eq_abs, abs_lateralSign, one_mul]

end Hilbert16.FlagContours

/-! ### Slice form of the angular estimates -/

namespace Hilbert16.FlagContours

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}

theorem mem_det (H : PathEstimates P D N width start) (σ : Bool) (j : Fin m) {u s : ℝ}
    (hu : start < u) (hs : |s| < width / P.rate j u) : atHeight σ u s ∈ (D σ j).domain :=
  H.determination_domain σ j ((mem_angularRange_atHeight σ).2 ⟨hu, hs⟩)

theorem rl_close (H : PathEstimates P D N width start) (σ : Bool) {j i : Fin m} (hji : j ≤ i)
    {u s : ℝ} (hu : start < u) (hs : |s| < width / P.rate j u) :
    |rl (D σ j) σ i u s - P.referenceLog i u| ≤ H.error.value u := by
  have h := H.angular_real σ j i _ hji ((mem_angularRange_atHeight σ).2 ⟨hu, hs⟩)
  simpa [rl, lg] using h

theorem th_close (H : PathEstimates P D N width start) (σ : Bool) {j i : Fin m} (hji : j ≤ i)
    {u s : ℝ} (hu : start < u) (hs : |s| < width / P.rate j u) :
    |th (D σ j) σ i u s - s * P.rate i u| ≤ H.error.value u * |s| * P.rate i u := by
  have h := H.angular_imaginary σ j i _ hji ((mem_angularRange_atHeight σ).2 ⟨hu, hs⟩)
  rw [atHeight_re, abs_atHeight_im, atHeight_im] at h
  have he : th (D σ j) σ i u s - s * P.rate i u =
      lateralSign σ * (((D σ j).logarithm i (atHeight σ u s)).im -
        lateralSign σ * s * P.rate i u) := by
    rw [th, lg]
    have := lateralSign_sq σ
    linear_combination (s * P.rate i u) * this
  rw [he, abs_mul, abs_lateralSign, one_mul]
  exact h

theorem th_gap_close (H : PathEstimates P D N width start) (σ : Bool) {j i l : Fin m}
    (hji : j ≤ i) (hil : i < l) {u s : ℝ} (hu : start < u) (hs : |s| < width / P.rate j u) :
    |th (D σ j) σ i u s - th (D σ j) σ l u s - s * (P.rate i u - P.rate l u)| ≤
      H.error.value u * |s| * (P.rate i u - P.rate l u) := by
  have h := H.angular_gap σ j i l _ hji hil ((mem_angularRange_atHeight σ).2 ⟨hu, hs⟩)
  rw [atHeight_re, abs_atHeight_im, atHeight_im, Complex.sub_im] at h
  have he : th (D σ j) σ i u s - th (D σ j) σ l u s - s * (P.rate i u - P.rate l u) =
      lateralSign σ * (((D σ j).logarithm i (atHeight σ u s)).im -
        ((D σ j).logarithm l (atHeight σ u s)).im -
        lateralSign σ * s * (P.rate i u - P.rate l u)) := by
    rw [th, th, lg, lg]
    have := lateralSign_sq σ
    linear_combination (s * (P.rate i u - P.rate l u)) * this
  rw [he, abs_mul, abs_lateralSign, one_mul]
  exact h

theorem th_speed (H : PathEstimates P D N width start) (σ : Bool) {j i : Fin m} (hji : j ≤ i)
    {u s : ℝ} (hu : start < u) (hs : |s| < width / P.rate j u) :
    ∃ d, HasDerivAt (th (D σ j) σ i u) d s ∧ |d - P.rate i u| ≤ H.error.value u * P.rate i u := by
  have hmem := mem_det H σ j hu hs
  refine ⟨_, th_hasDerivAt (D σ j) σ i hmem, ?_⟩
  have h := H.angular_speed σ j i _ hji ((mem_angularRange_atHeight σ).2 ⟨hu, hs⟩)
  rwa [atHeight_re] at h

theorem lg_speed (H : PathEstimates P D N width start) (σ : Bool) {j i : Fin m} (hji : j ≤ i)
    {u s : ℝ} (hu : start < u) (hs : |s| < width / P.rate j u) :
    ∃ d, HasDerivAt (lg (D σ j) σ i u) d s ∧
      ‖d‖ ≤ H.constant * P.referenceLog i u *
        (1 + Real.log (P.referenceLog i u)) ^ H.polylogPower := by
  have hmem := mem_det H σ j hu hs
  refine ⟨_, lg_hasDerivAt (D σ j) σ i hmem, ?_⟩
  rw [norm_deriv_lg (D σ j) σ i hmem]
  have h := H.vertical_jets σ j i 1 _ hji le_rfl (by norm_num)
    ((mem_angularRange_atHeight σ).2 ⟨hu, hs⟩)
  simp only [atHeight_re, atHeight_im, realJet, Function.iterate_one] at h
  exact h

end Hilbert16.FlagContours
