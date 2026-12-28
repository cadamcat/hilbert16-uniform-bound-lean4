import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!
# Logarithmic maximum principle on a window with lateral angles and end barriers

A holomorphic function on a bounded window, read in a holomorphic coordinate `ζ = X + iY`
whose angle stays within `π/2 + δ`, is bounded on the window by the exponential of an affine
interpolation in `Y` of its two lateral logarithmic bounds, plus two decaying cosine end
barriers `K e^{-κ(X - X_l)}` and `K e^{-κ(X_r - X)}`. No injectivity of `ζ` is used.
Source: 03-separation.tex:1171–1197.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalWindowLimits

open Set Filter Bornology

/-- The affine lateral interpolation plus the two end barriers, at a coordinate value `w`.
The slope `β` and level `γ` interpolate `log ηp` at angle `π/2 − δ` and `log ηm` at `−(π/2 − δ)`
with slack `2δ|β|`; the barrier weight `K` lifts the minimum over `|Y| ≤ π/2 + δ` to `log M`
at the ends. Source: 03-separation.tex:1171–1197. -/
def windowMajorant (δ κ ηp ηm M Xl Xr : ℝ) (w : ℂ) : ℝ :=
  let β := (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)
  let γ := (Real.log ηp + Real.log ηm) / 2 + |β| * (2 * δ)
  let K := max 0 ((Real.log M - (γ - |β| * (Real.pi / 2 + δ))) /
    Real.cos (κ * (Real.pi / 2 + δ)))
  γ + β * w.im + K * (Real.exp (-κ * (w.re - Xl)) + Real.exp (-κ * (Xr - w.re)))

private theorem norm_le_exp_re_of_frontier_aux {W : Set ℂ} (hW : IsBounded W) {f H : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f W) (hH : DiffContOnCl ℂ H W)
    (hfront : ∀ z ∈ frontier W, ‖f z‖ ≤ Real.exp (H z).re) :
    ∀ z ∈ closure W, ‖f z‖ ≤ Real.exp (H z).re := by
  let g : ℂ → ℂ := fun z => Complex.exp (-H z) • f z
  have hg : DiffContOnCl ℂ g W := by
    have hneg : DiffContOnCl ℂ (-H) W := hH.neg
    have hexp : DiffContOnCl ℂ (fun z => Complex.exp (-H z)) W :=
      Complex.differentiable_exp.comp_diffContOnCl hneg
    exact hexp.smul hf
  have hg_le : ∀ z ∈ frontier W, ‖g z‖ ≤ 1 := by
    intro z hz
    have hfz := hfront z hz
    dsimp [g]
    rw [norm_mul, Complex.norm_exp, Complex.neg_re]
    have hpos : 0 ≤ Real.exp (-(H z).re) := (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_left hfz hpos
    refine hmul.trans ?_
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  intro z hz
  have hgz := Complex.norm_le_of_forall_mem_frontier_norm_le hW hg hg_le hz
  dsimp [g] at hgz
  rw [norm_mul, Complex.norm_exp, Complex.neg_re] at hgz
  have hpos : 0 < Real.exp (H z).re := Real.exp_pos _
  have := mul_le_mul_of_nonneg_left hgz hpos.le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at this
  exact this

private lemma cos_bounds_of_angle {κ Y δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (hκδ : κ * (Real.pi / 2 + δ) < Real.pi / 2) (hY : |Y| ≤ Real.pi / 2 + δ) :
    0 < Real.cos (κ * (Real.pi / 2 + δ)) ∧
    Real.cos (κ * (Real.pi / 2 + δ)) ≤ Real.cos (κ * Y) ∧
    Real.cos (κ * Y) ≤ 1 ∧
    0 ≤ Real.cos (κ * Y) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hposL : 0 < Real.pi / 2 + δ := by linarith
  have hκL_pos : 0 < κ * (Real.pi / 2 + δ) := mul_pos hκ hposL
  have hcosL_pos : 0 < Real.cos (κ * (Real.pi / 2 + δ)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith
    · exact hκδ
  have h_abs_le : |κ * Y| ≤ κ * (Real.pi / 2 + δ) := by
    rw [abs_mul, abs_of_pos hκ]
    exact mul_le_mul_of_nonneg_left hY hκ.le
  have h_le_pi : κ * (Real.pi / 2 + δ) ≤ Real.pi := by linarith
  have hcos_le : Real.cos (κ * (Real.pi / 2 + δ)) ≤ Real.cos (κ * Y) := by
    rw [← Real.cos_abs (κ * Y)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h_le_pi h_abs_le
  refine ⟨hcosL_pos, hcos_le, Real.cos_le_one _, hcosL_pos.le.trans hcos_le⟩

private lemma lateral_upper_bound (ηp ηm : ℝ) {δ Y β γ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 4)
    (hβ : β = (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ))
    (hγ : γ = (Real.log ηp + Real.log ηm) / 2 + |β| * (2 * δ))
    (hY_ge : Real.pi / 2 - δ ≤ Y) (hY_le : Y ≤ Real.pi / 2 + δ) :
    Real.log ηp ≤ γ + β * Y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdenom : Real.pi - 2 * δ ≠ 0 := by linarith
  have hβ_mul : β * (Real.pi / 2 - δ) = (Real.log ηp - Real.log ηm) / 2 := by
    rw [hβ]
    have h1 : Real.pi / 2 - δ = (Real.pi - 2 * δ) / 2 := by ring
    have h2 : (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ) * ((Real.pi - 2 * δ) / 2) =
      ((Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ) * (Real.pi - 2 * δ)) / 2 := by ring
    rw [h1, h2, div_mul_cancel₀ _ hdenom]
  have h_eq : γ + β * Y - Real.log ηp = |β| * (2 * δ) + β * (Y - (Real.pi / 2 - δ)) := by
    rw [hγ]
    linear_combination hβ_mul
  rw [← sub_nonneg, h_eq]
  have hu_nonneg : 0 ≤ Y - (Real.pi / 2 - δ) := by linarith
  have hu_le : Y - (Real.pi / 2 - δ) ≤ 2 * δ := by linarith
  rcases le_total 0 β with hβ0 | hβ0
  · have h1 : 0 ≤ |β| * (2 * δ) := mul_nonneg (abs_nonneg _) (by linarith)
    have h2 : 0 ≤ β * (Y - (Real.pi / 2 - δ)) := mul_nonneg hβ0 hu_nonneg
    linarith
  · rw [abs_of_nonpos hβ0]
    have : -β * (2 * δ) + β * (Y - (Real.pi / 2 - δ)) = (-β) * (2 * δ - (Y - (Real.pi / 2 - δ))) := by ring
    rw [this]
    exact mul_nonneg (by linarith) (by linarith)

private lemma lateral_lower_bound (ηp ηm : ℝ) {δ Y β γ : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 4)
    (hβ : β = (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ))
    (hγ : γ = (Real.log ηp + Real.log ηm) / 2 + |β| * (2 * δ))
    (hY_le : Y ≤ -(Real.pi / 2 - δ)) (hY_ge : -(Real.pi / 2 + δ) ≤ Y) :
    Real.log ηm ≤ γ + β * Y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdenom : Real.pi - 2 * δ ≠ 0 := by linarith
  have hβ_mul : β * (Real.pi / 2 - δ) = (Real.log ηp - Real.log ηm) / 2 := by
    rw [hβ]
    have h1 : Real.pi / 2 - δ = (Real.pi - 2 * δ) / 2 := by ring
    have h2 : (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ) * ((Real.pi - 2 * δ) / 2) =
      ((Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ) * (Real.pi - 2 * δ)) / 2 := by ring
    rw [h1, h2, div_mul_cancel₀ _ hdenom]
  have h_eq : γ + β * Y - Real.log ηm = |β| * (2 * δ) + β * (Y + (Real.pi / 2 - δ)) := by
    rw [hγ]
    linear_combination -hβ_mul
  rw [← sub_nonneg, h_eq]
  have hv_nonneg : 0 ≤ -(Y + (Real.pi / 2 - δ)) := by linarith
  have hv_le : -(Y + (Real.pi / 2 - δ)) ≤ 2 * δ := by linarith
  rcases le_total 0 β with hβ0 | hβ0
  · rw [abs_of_nonneg hβ0]
    have : β * (2 * δ) + β * (Y + (Real.pi / 2 - δ)) = β * (2 * δ - -(Y + (Real.pi / 2 - δ))) := by ring
    rw [this]
    exact mul_nonneg hβ0 (by linarith)
  · have h1 : 0 ≤ |β| * (2 * δ) := mul_nonneg (abs_nonneg _) (by linarith)
    have h2 : 0 ≤ β * (Y + (Real.pi / 2 - δ)) := by
      have : β * (Y + (Real.pi / 2 - δ)) = (-β) * -(Y + (Real.pi / 2 - δ)) := by ring
      rw [this]
      exact mul_nonneg (by linarith) hv_nonneg
    linarith

private lemma barrier_term_re (γ β K κ Xl Xr : ℝ) (w : ℂ) :
    ((γ : ℂ) + (β : ℂ) * (-Complex.I * w) +
      (K : ℂ) * Complex.exp (-(κ : ℂ) * (w - (Xl : ℂ))) +
      (K : ℂ) * Complex.exp ((κ : ℂ) * (w - (Xr : ℂ)))).re =
    γ + β * w.im +
      K * Real.exp (-κ * (w.re - Xl)) * Real.cos (κ * w.im) +
      K * Real.exp (κ * (w.re - Xr)) * Real.cos (κ * w.im) := by
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.sub_im,
    Complex.exp_re]
  have h1 : -κ * (w.im - 0) + -0 * (w.re - Xl) = -(κ * w.im) := by ring
  have h2 : κ * (w.im - 0) + 0 * (w.re - Xr) = κ * w.im := by ring
  have h3 : -κ * (w.re - Xl) - -0 * (w.im - 0) = -κ * (w.re - Xl) := by ring
  have h4 : κ * (w.re - Xr) - 0 * (w.im - 0) = κ * (w.re - Xr) := by ring
  rw [h1, h2, h3, h4, Real.cos_neg]
  ring

private lemma log_M_le_barrier_val {δ κ β γ K M : ℝ}
    (hcos : 0 < Real.cos (κ * (Real.pi / 2 + δ)))
    (hK : (Real.log M - (γ - |β| * (Real.pi / 2 + δ))) / Real.cos (κ * (Real.pi / 2 + δ)) ≤ K) :
    Real.log M ≤ γ - |β| * (Real.pi / 2 + δ) + K * Real.cos (κ * (Real.pi / 2 + δ)) := by
  have := (div_le_iff₀ hcos).mp hK
  linarith

private lemma beta_mul_ge_neg_abs (β : ℝ) {Y Λ : ℝ} (hY : |Y| ≤ Λ) :
    -|β| * Λ ≤ β * Y := by
  have h1 : -|β * Y| ≤ β * Y := neg_abs_le _
  have h2 : |β * Y| ≤ |β| * Λ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hY (abs_nonneg _)
  linarith

private lemma one_le_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.exp t := by
  rw [← Real.exp_zero]
  exact Real.exp_le_exp.mpr ht

private lemma barrier_re_le_windowMajorant (δ κ ηp ηm M Xl Xr : ℝ) (w : ℂ)
    {β γ K : ℝ} (hK : 0 ≤ K) (hcos1 : Real.cos (κ * w.im) ≤ 1)
    (h_wm : windowMajorant δ κ ηp ηm M Xl Xr w =
      γ + β * w.im + K * (Real.exp (-κ * (w.re - Xl)) + Real.exp (-κ * (Xr - w.re)))) :
    γ + β * w.im +
      K * Real.exp (-κ * (w.re - Xl)) * Real.cos (κ * w.im) +
      K * Real.exp (κ * (w.re - Xr)) * Real.cos (κ * w.im) ≤
    windowMajorant δ κ ηp ηm M Xl Xr w := by
  rw [h_wm]
  have h_eq : κ * (w.re - Xr) = -κ * (Xr - w.re) := by ring
  rw [h_eq]
  have h1 : K * Real.exp (-κ * (w.re - Xl)) * Real.cos (κ * w.im) ≤
      K * Real.exp (-κ * (w.re - Xl)) := by
    have hpos : 0 ≤ K * Real.exp (-κ * (w.re - Xl)) :=
      mul_nonneg hK (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left hcos1 hpos
    simpa using this
  have h2 : K * Real.exp (-κ * (Xr - w.re)) * Real.cos (κ * w.im) ≤
      K * Real.exp (-κ * (Xr - w.re)) := by
    have hpos : 0 ≤ K * Real.exp (-κ * (Xr - w.re)) :=
      mul_nonneg hK (Real.exp_pos _).le
    have := mul_le_mul_of_nonneg_left hcos1 hpos
    simpa using this
  linarith

/-- The window estimate: lateral bounds `ηp`, `ηm` at angles near `±π/2`, the bound `M` at
both ends beyond `Xl` and `Xr`, and angles within `π/2 + δ` give the majorant
`exp (windowMajorant …)` on the closed window. Source: 03-separation.tex:1171–1197. -/
theorem window_barrier_bound {W : Set ℂ} (hW : IsBounded W) {f ζ : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f W) (hζ : DiffContOnCl ℂ ζ W)
    {δ κ ηp ηm M Xl Xr : ℝ} (hδ : 0 < δ) (hδπ : δ < Real.pi / 4) (hκ : 0 < κ)
    (hκδ : κ * (Real.pi / 2 + δ) < Real.pi / 2)
    (hηp : 0 < ηp) (hηm : 0 < ηm) (hM : 0 < M)
    (hangle : ∀ z ∈ closure W, |(ζ z).im| ≤ Real.pi / 2 + δ)
    (hfront : ∀ z ∈ frontier W,
      (Real.pi / 2 - δ ≤ (ζ z).im ∧ ‖f z‖ ≤ ηp) ∨
      ((ζ z).im ≤ -(Real.pi / 2 - δ) ∧ ‖f z‖ ≤ ηm) ∨
      ((ζ z).re ≤ Xl ∧ ‖f z‖ ≤ M) ∨ (Xr ≤ (ζ z).re ∧ ‖f z‖ ≤ M)) :
    ∀ z ∈ closure W, ‖f z‖ ≤ Real.exp (windowMajorant δ κ ηp ηm M Xl Xr (ζ z)) := by
  set β := (Real.log ηp - Real.log ηm) / (Real.pi - 2 * δ)
  set γ := (Real.log ηp + Real.log ηm) / 2 + |β| * (2 * δ)
  set K := max 0 ((Real.log M - (γ - |β| * (Real.pi / 2 + δ))) /
    Real.cos (κ * (Real.pi / 2 + δ)))
  let H : ℂ → ℂ := fun z =>
    (γ : ℂ) + (β : ℂ) * (-Complex.I * ζ z) +
      (K : ℂ) * Complex.exp (-(κ : ℂ) * (ζ z - (Xl : ℂ))) +
      (K : ℂ) * Complex.exp ((κ : ℂ) * (ζ z - (Xr : ℂ)))
  have hH_diff : DiffContOnCl ℂ H W := by
    have h1 : DiffContOnCl ℂ (fun z => (β : ℂ) * (-Complex.I * ζ z)) W := by
      have : (fun z => (β : ℂ) * (-Complex.I * ζ z)) =
        (fun z => (β : ℂ) • ((-Complex.I) • ζ z)) := by
        ext z; simp [smul_eq_mul]
      rw [this]
      exact (hζ.const_smul (-Complex.I)).const_smul (β : ℂ)
    have h2 : DiffContOnCl ℂ (fun z => (K : ℂ) * Complex.exp (-(κ : ℂ) * (ζ z - (Xl : ℂ)))) W := by
      have hsub : DiffContOnCl ℂ (fun z => ζ z - (Xl : ℂ)) W := hζ.sub_const (Xl : ℂ)
      have hsmul : DiffContOnCl ℂ (fun z => -(κ : ℂ) * (ζ z - (Xl : ℂ))) W := by
        have : (fun z => -(κ : ℂ) * (ζ z - (Xl : ℂ))) =
          (fun z => (-(κ : ℂ)) • (ζ z - (Xl : ℂ))) := by ext; simp [smul_eq_mul]
        rw [this]
        exact hsub.const_smul (-(κ : ℂ))
      have hexp : DiffContOnCl ℂ (fun z => Complex.exp (-(κ : ℂ) * (ζ z - (Xl : ℂ)))) W :=
        Complex.differentiable_exp.comp_diffContOnCl hsmul
      have : (fun z => (K : ℂ) * Complex.exp (-(κ : ℂ) * (ζ z - (Xl : ℂ)))) =
        (fun z => (K : ℂ) • Complex.exp (-(κ : ℂ) * (ζ z - (Xl : ℂ)))) := by ext; simp [smul_eq_mul]
      rw [this]
      exact hexp.const_smul (K : ℂ)
    have h3 : DiffContOnCl ℂ (fun z => (K : ℂ) * Complex.exp ((κ : ℂ) * (ζ z - (Xr : ℂ)))) W := by
      have hsub : DiffContOnCl ℂ (fun z => ζ z - (Xr : ℂ)) W := hζ.sub_const (Xr : ℂ)
      have hsmul : DiffContOnCl ℂ (fun z => (κ : ℂ) * (ζ z - (Xr : ℂ))) W := by
        have : (fun z => (κ : ℂ) * (ζ z - (Xr : ℂ))) =
          (fun z => (κ : ℂ) • (ζ z - (Xr : ℂ))) := by ext; simp [smul_eq_mul]
        rw [this]
        exact hsub.const_smul (κ : ℂ)
      have hexp : DiffContOnCl ℂ (fun z => Complex.exp ((κ : ℂ) * (ζ z - (Xr : ℂ)))) W :=
        Complex.differentiable_exp.comp_diffContOnCl hsmul
      have : (fun z => (K : ℂ) * Complex.exp ((κ : ℂ) * (ζ z - (Xr : ℂ)))) =
        (fun z => (K : ℂ) • Complex.exp ((κ : ℂ) * (ζ z - (Xr : ℂ)))) := by ext; simp [smul_eq_mul]
      rw [this]
      exact hexp.const_smul (K : ℂ)
    exact ((diffContOnCl_const.add h1).add h2).add h3

  have hK_nonneg : 0 ≤ K := le_max_left 0 _
  have hK_ge : (Real.log M - (γ - |β| * (Real.pi / 2 + δ))) /
      Real.cos (κ * (Real.pi / 2 + δ)) ≤ K := le_max_right 0 _

  have hH_re : ∀ z, (H z).re =
      γ + β * (ζ z).im +
      K * Real.exp (-κ * ((ζ z).re - Xl)) * Real.cos (κ * (ζ z).im) +
      K * Real.exp (κ * ((ζ z).re - Xr)) * Real.cos (κ * (ζ z).im) := fun z =>
    barrier_term_re γ β K κ Xl Xr (ζ z)

  have h_front_le : ∀ z ∈ frontier W, ‖f z‖ ≤ Real.exp (H z).re := by
    intro z hz
    have hz_cl : z ∈ closure W := frontier_subset_closure hz
    have h_ang := hangle z hz_cl
    rcases cos_bounds_of_angle hκ hδ hκδ h_ang with ⟨hcosL_pos, hcosL_le, hcos1, hcos0⟩
    have hterm1_nonneg : 0 ≤ K * Real.exp (-κ * ((ζ z).re - Xl)) * Real.cos (κ * (ζ z).im) :=
      mul_nonneg (mul_nonneg hK_nonneg (Real.exp_pos _).le) hcos0
    have hterm2_nonneg : 0 ≤ K * Real.exp (κ * ((ζ z).re - Xr)) * Real.cos (κ * (ζ z).im) :=
      mul_nonneg (mul_nonneg hK_nonneg (Real.exp_pos _).le) hcos0
    have hlogM := log_M_le_barrier_val hcosL_pos hK_ge
    have h_beta_ge := beta_mul_ge_neg_abs β h_ang
    rcases hfront z hz with (h1 | h2 | h3 | h4)
    · -- Lateral upper
      have h_ang_le : (ζ z).im ≤ Real.pi / 2 + δ := (abs_le.mp h_ang).2
      have h_lat : Real.log ηp ≤ γ + β * (ζ z).im :=
        lateral_upper_bound ηp ηm hδ hδπ rfl rfl h1.1 h_ang_le
      have h_re_ge : Real.log ηp ≤ (H z).re := by
        rw [hH_re]
        linarith
      have h_exp_ge : ηp ≤ Real.exp (H z).re := by
        rw [← Real.exp_log hηp]
        exact Real.exp_le_exp.mpr h_re_ge
      exact h1.2.trans h_exp_ge
    · -- Lateral lower
      have h_ang_ge : -(Real.pi / 2 + δ) ≤ (ζ z).im := (abs_le.mp h_ang).1
      have h_lat : Real.log ηm ≤ γ + β * (ζ z).im :=
        lateral_lower_bound ηp ηm hδ hδπ rfl rfl h2.1 h_ang_ge
      have h_re_ge : Real.log ηm ≤ (H z).re := by
        rw [hH_re]
        linarith
      have h_exp_ge : ηm ≤ Real.exp (H z).re := by
        rw [← Real.exp_log hηm]
        exact Real.exp_le_exp.mpr h_re_ge
      exact h2.2.trans h_exp_ge
    · -- Left end
      have h_exp_left : 1 ≤ Real.exp (-κ * ((ζ z).re - Xl)) := by
        apply one_le_exp_of_nonneg
        nlinarith
      have h_term1_ge : K * Real.cos (κ * (Real.pi / 2 + δ)) ≤
          K * Real.exp (-κ * ((ζ z).re - Xl)) * Real.cos (κ * (ζ z).im) := by
        have h_prod : 1 * Real.cos (κ * (Real.pi / 2 + δ)) ≤
            Real.exp (-κ * ((ζ z).re - Xl)) * Real.cos (κ * (ζ z).im) :=
          mul_le_mul h_exp_left hcosL_le hcosL_pos.le (Real.exp_pos _).le
        rw [one_mul] at h_prod
        have := mul_le_mul_of_nonneg_left h_prod hK_nonneg
        simpa [mul_assoc] using this
      have h_re_ge : Real.log M ≤ (H z).re := by
        rw [hH_re]
        linarith
      have h_exp_ge : M ≤ Real.exp (H z).re := by
        rw [← Real.exp_log hM]
        exact Real.exp_le_exp.mpr h_re_ge
      exact h3.2.trans h_exp_ge
    · -- Right end
      have h_exp_right : 1 ≤ Real.exp (κ * ((ζ z).re - Xr)) := by
        apply one_le_exp_of_nonneg
        nlinarith
      have h_term2_ge : K * Real.cos (κ * (Real.pi / 2 + δ)) ≤
          K * Real.exp (κ * ((ζ z).re - Xr)) * Real.cos (κ * (ζ z).im) := by
        have h_prod : 1 * Real.cos (κ * (Real.pi / 2 + δ)) ≤
            Real.exp (κ * ((ζ z).re - Xr)) * Real.cos (κ * (ζ z).im) :=
          mul_le_mul h_exp_right hcosL_le hcosL_pos.le (Real.exp_pos _).le
        rw [one_mul] at h_prod
        have := mul_le_mul_of_nonneg_left h_prod hK_nonneg
        simpa [mul_assoc] using this
      have h_re_ge : Real.log M ≤ (H z).re := by
        rw [hH_re]
        linarith
      have h_exp_ge : M ≤ Real.exp (H z).re := by
        rw [← Real.exp_log hM]
        exact Real.exp_le_exp.mpr h_re_ge
      exact h4.2.trans h_exp_ge

  have h_max := norm_le_exp_re_of_frontier_aux hW hf hH_diff h_front_le
  intro z hz
  have h_fz_le := h_max z hz
  have h_ang := hangle z hz
  rcases cos_bounds_of_angle hκ hδ hκδ h_ang with ⟨-, -, hcos1, -⟩
  have h_maj := barrier_re_le_windowMajorant δ κ ηp ηm M Xl Xr (ζ z) hK_nonneg hcos1 rfl
  have h_maj2 : (H z).re ≤ windowMajorant δ κ ηp ηm M Xl Xr (ζ z) := by
    rw [hH_re z]
    exact h_maj
  exact h_fz_le.trans (Real.exp_le_exp.mpr h_maj2)

end Hilbert16.PackageProofs.TerminalWindowLimits
