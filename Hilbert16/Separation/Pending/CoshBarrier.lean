import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
/-!
The hyperbolic-cosine barrier of a logarithmic box. In a coordinate `L` whose
imaginary part stays in `[-π/2, π/2]`, the real part of
`cosh (κ (L - x₀))`, `0 < κ < 1`, is at least `cosh (κ (Re L - x₀)) cos (κ π/2)`,
so it pays an end loss `B` where `|Re L - x₀| ≥ R` at the cost
`B cosh κ / (cos (κ π / 2) cosh (κ R))` near `Re L = x₀`.
Source: 03-separation.tex:486–494.
-/

open Set Complex

namespace Hilbert16.Separation

-- Proof sketch. Φ = A + (B / cos (κπ/2)) cosh (κ (L - x₀)) / cosh (κ R) is DiffContOnCl on U
-- (composition with `L`). `Re cosh (κ (X + iY)) = cosh (κ X) cos (κ Y)` (`Complex.cosh_add`, real
-- cosh/cos), and |κ Y| ≤ κπ/2 < π/2 gives cos (κ Y) ≥ cos (κπ/2) > 0, so Re Φ ≥ A on closure U and
-- Re Φ ≥ A + B at frontier points with |Re L - x₀| ≥ R. Hence ‖h e^{-Φ}‖ ≤ e^0 = 1 on the frontier,
-- and `Complex.norm_le_of_forall_mem_frontier_norm_le` (U bounded) gives ‖h w‖ ≤ exp (Re Φ w) inside;
-- at w with |Re L w - x₀| ≤ 1, Re Φ w ≤ A + (B / cos (κπ/2)) cosh κ / cosh (κ R).
theorem norm_le_of_cosh_barrier {U : Set ℂ} {h L : ℂ → ℂ} {κ R x₀ A B : ℝ}
    (hU : Bornology.IsBounded U) (hh : DiffContOnCl ℂ h U) (hL : DiffContOnCl ℂ L U)
    (hκ : 0 < κ) (hκ1 : κ < 1) (hR : 0 < R) (hB : 0 ≤ B)
    (hangle : ∀ w ∈ closure U, |(L w).im| ≤ Real.pi / 2)
    (hfrontier : ∀ w ∈ frontier U, ‖h w‖ ≤ Real.exp A ∨
      (R ≤ |(L w).re - x₀| ∧ ‖h w‖ ≤ Real.exp (A + B)))
    {w : ℂ} (hw : w ∈ U) (hcenter : |(L w).re - x₀| ≤ 1) :
    ‖h w‖ ≤ Real.exp (A + B / Real.cos (κ * (Real.pi / 2)) *
      (Real.cosh κ / Real.cosh (κ * R))) := by
  let c : ℝ := Real.cos (κ * (Real.pi / 2))
  let d : ℝ := Real.cosh (κ * R)
  let q : ℝ := B / c / d
  let T : ℂ → ℂ := fun z => (κ : ℂ) * (L z - x₀)
  let Φ : ℂ → ℂ := fun z => (q : ℂ) * Complex.cosh (T z)
  let g : ℂ → ℂ := fun z => Complex.exp (-(A : ℂ) - Φ z) * h z
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < c := by
    dsimp [c]
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [hκ, hpi]
    · nlinarith [hκ1, hpi]
  have hd : 0 < d := by
    dsimp [d]
    exact Real.cosh_pos _
  have hq : 0 ≤ q := by
    dsimp [q]
    positivity
  have hangleTop : κ * (Real.pi / 2) < Real.pi / 2 := by
    nlinarith [hκ1, hpi]
  have hT (z : ℂ) : T z =
      ((κ * ((L z).re - x₀) : ℝ) : ℂ) +
        (κ * (L z).im : ℝ) * Complex.I := by
    apply Complex.ext
    · simp [T, Complex.mul_re]
    · simp [T, Complex.mul_im]
  have hCoshRect (x y : ℝ) :
      (Complex.cosh ((x : ℂ) + (y : ℂ) * Complex.I)).re =
        Real.cosh x * Real.cos y := by
    rw [Complex.cosh_add]
    simp [Complex.cosh_mul_I, Complex.sinh_mul_I,
      Complex.cosh_ofReal_re, Complex.cosh_ofReal_im,
      Complex.sinh_ofReal_re, Complex.sinh_ofReal_im,
      Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  have hcoshRe (z : ℂ) :
      (Complex.cosh (T z)).re =
        Real.cosh (κ * ((L z).re - x₀)) * Real.cos (κ * (L z).im) := by
    rw [hT z]
    exact hCoshRect (κ * ((L z).re - x₀)) (κ * (L z).im)
  have hPhiRe (z : ℂ) :
      (Φ z).re = q * Real.cosh (κ * ((L z).re - x₀)) *
        Real.cos (κ * (L z).im) := by
    dsimp [Φ]
    rw [Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hcoshRe z]
    ring
  have hcosLower (z : ℂ) (hz : z ∈ closure U) :
      c ≤ Real.cos (κ * (L z).im) := by
    dsimp [c]
    have hmag : |κ * (L z).im| ≤ κ * (Real.pi / 2) := by
      calc
        |κ * (L z).im| = κ * |(L z).im| := by rw [abs_mul, abs_of_pos hκ]
        _ ≤ κ * (Real.pi / 2) := mul_le_mul_of_nonneg_left (hangle z hz) hκ.le
    have hcmp := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (κ * (L z).im))
      (by linarith [hangleTop, hpi]) hmag
    simpa only [Real.cos_abs] using hcmp
  have hPhiNonneg (z : ℂ) (hz : z ∈ closure U) : 0 ≤ (Φ z).re := by
    rw [hPhiRe]
    exact mul_nonneg (mul_nonneg hq (Real.cosh_pos _).le)
      (le_trans hc.le (hcosLower z hz))
  have hcoshMono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
      Real.cosh x ≤ Real.cosh y := by
    have hex : 1 ≤ Real.exp x := by
      simpa using Real.exp_le_exp.mpr hx
    have hey : 1 ≤ Real.exp y := by
      simpa using Real.exp_le_exp.mpr (hx.trans hxy)
    have hxyExp : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
    have hprod : 1 ≤ Real.exp x * Real.exp y := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hex) (sub_nonneg.mpr hey)]
    have hnum : 0 ≤ (Real.exp y - Real.exp x) * (Real.exp x * Real.exp y - 1) :=
      mul_nonneg (sub_nonneg.mpr hxyExp) (sub_nonneg.mpr hprod)
    have hden : 0 < 2 * Real.exp x * Real.exp y := by positivity
    have hiden :
        (Real.exp y + (Real.exp y)⁻¹) / 2 -
          (Real.exp x + (Real.exp x)⁻¹) / 2 =
        ((Real.exp y - Real.exp x) * (Real.exp x * Real.exp y - 1)) /
          (2 * Real.exp x * Real.exp y) := by
      field_simp [ne_of_gt (Real.exp_pos x), ne_of_gt (Real.exp_pos y)]
      ring
    rw [Real.cosh_eq, Real.cosh_eq, Real.exp_neg, Real.exp_neg]
    rw [← sub_nonneg, hiden]
    exact div_nonneg hnum hden.le
  have hcoshFar (z : ℂ) (hz : z ∈ closure U)
      (hfar : R ≤ |(L z).re - x₀|) :
      d ≤ Real.cosh (κ * ((L z).re - x₀)) := by
    dsimp [d]
    calc
      Real.cosh (κ * R) = Real.cosh |κ * R| := (Real.cosh_abs _).symm
      _ ≤ Real.cosh |κ * ((L z).re - x₀)| := hcoshMono (abs_nonneg _)
        (calc
          |κ * R| = κ * R := by rw [abs_mul, abs_of_pos hκ, abs_of_pos hR]
          _ ≤ κ * |(L z).re - x₀| := mul_le_mul_of_nonneg_left hfar hκ.le
          _ = |κ * ((L z).re - x₀)| := by rw [abs_mul, abs_of_pos hκ])
      _ = Real.cosh (κ * ((L z).re - x₀)) := Real.cosh_abs _
  have hPhiFar (z : ℂ) (hz : z ∈ closure U)
      (hfar : R ≤ |(L z).re - x₀|) : B ≤ (Φ z).re := by
    rw [hPhiRe]
    have hcosh := hcoshFar z hz hfar
    have hcos := hcosLower z hz
    have hratio₁ : 1 ≤ Real.cosh (κ * ((L z).re - x₀)) / d := by
      apply (le_div_iff₀ hd).2
      simpa using hcosh
    have hratio₂ : 1 ≤ Real.cos (κ * (L z).im) / c := by
      apply (le_div_iff₀ hc).2
      simpa using hcos
    have hratio : 1 ≤
        Real.cosh (κ * ((L z).re - x₀)) / d * (Real.cos (κ * (L z).im) / c) := by
      calc
        1 = 1 * 1 := by ring
        _ ≤ Real.cosh (κ * ((L z).re - x₀)) / d *
            (Real.cos (κ * (L z).im) / c) :=
          mul_le_mul hratio₁ hratio₂ (by norm_num) (by positivity)
    have heq : q * Real.cosh (κ * ((L z).re - x₀)) *
        Real.cos (κ * (L z).im) =
        B * (Real.cosh (κ * ((L z).re - x₀)) / d *
          (Real.cos (κ * (L z).im) / c)) := by
      dsimp [q]
      field_simp [hc.ne', hd.ne']
    rw [heq]
    nlinarith [mul_nonneg hB (sub_nonneg.mpr hratio)]
  have hPhiUpper (z : ℂ) (hcenter' : |(L z).re - x₀| ≤ 1) :
      (Φ z).re ≤ q * Real.cosh κ := by
    rw [hPhiRe]
    have hcosh : Real.cosh (κ * ((L z).re - x₀)) ≤ Real.cosh κ := by
      calc
        Real.cosh (κ * ((L z).re - x₀)) =
            Real.cosh |κ * ((L z).re - x₀)| := (Real.cosh_abs _).symm
        _ ≤ Real.cosh κ := hcoshMono (abs_nonneg _)
          (calc
            |κ * ((L z).re - x₀)| = κ * |(L z).re - x₀| := by
              rw [abs_mul, abs_of_pos hκ]
            _ ≤ κ * 1 := mul_le_mul_of_nonneg_left hcenter' hκ.le
            _ = κ := by ring)
    calc
      q * Real.cosh (κ * ((L z).re - x₀)) * Real.cos (κ * (L z).im) ≤
          q * Real.cosh (κ * ((L z).re - x₀)) * 1 := by
        exact mul_le_mul_of_nonneg_left (Real.cos_le_one _) (by positivity)
      _ = q * Real.cosh (κ * ((L z).re - x₀)) := by ring
      _ ≤ q * Real.cosh κ := mul_le_mul_of_nonneg_left hcosh hq
  have hPhi : DiffContOnCl ℂ Φ U := by
    have harg : DiffContOnCl ℂ T U :=
      (hL.sub_const (x₀ : ℂ)).const_smul (κ : ℂ)
    have he₁ : DiffContOnCl ℂ (fun z => Complex.exp (T z)) U :=
      Complex.differentiable_exp.comp_diffContOnCl harg
    have he₂ : DiffContOnCl ℂ (fun z => Complex.exp (-(T z))) U :=
      Complex.differentiable_exp.comp_diffContOnCl harg.neg
    have hcosh : DiffContOnCl ℂ (fun z => Complex.cosh (T z)) U := by
      have hbase := (he₁.const_smul ((2 : ℂ)⁻¹)).add
        (he₂.const_smul ((2 : ℂ)⁻¹))
      have hfun : (fun z : ℂ => Complex.cosh (T z)) =
          ((2 : ℂ)⁻¹ • (fun z => Complex.exp (T z)) +
            (2 : ℂ)⁻¹ • (fun z => Complex.exp (-(T z)))) := by
        funext z
        change (Complex.exp (T z) + Complex.exp (-(T z))) / 2 =
          (2 : ℂ)⁻¹ * Complex.exp (T z) +
            (2 : ℂ)⁻¹ * Complex.exp (-(T z))
        ring
      rw [hfun]
      exact hbase
    change DiffContOnCl ℂ (fun z => (q : ℂ) • Complex.cosh (T z)) U
    exact hcosh.const_smul (q : ℂ)
  have hg : DiffContOnCl ℂ g U := by
    dsimp [g]
    let e := Complex.differentiable_exp.comp_diffContOnCl
      (hPhi.const_sub (-(A : ℂ)))
    exact ⟨e.differentiableOn.mul hh.differentiableOn,
      e.continuousOn.mul hh.continuousOn⟩
  have hnorm (z : ℂ) : ‖g z‖ = ‖h z‖ * Real.exp (-A - (Φ z).re) := by
    simp [g, Complex.norm_exp, Complex.sub_re, Complex.neg_re, mul_comm]
  have hfrontg : ∀ z ∈ frontier U, ‖g z‖ ≤ 1 := by
    intro z hz
    rcases hfrontier z hz with htop | ⟨hfar, hbound⟩
    · rw [hnorm]
      calc
        ‖h z‖ * Real.exp (-A - (Φ z).re) ≤
            Real.exp A * Real.exp (-A - (Φ z).re) :=
          mul_le_mul_of_nonneg_right htop (Real.exp_pos _).le
        _ = Real.exp (-(Φ z).re) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hPhiNonneg z (frontier_subset_closure hz)])
    · rw [hnorm]
      have hfar' := hPhiFar z (frontier_subset_closure hz) hfar
      calc
        ‖h z‖ * Real.exp (-A - (Φ z).re) ≤
            Real.exp (A + B) * Real.exp (-A - (Φ z).re) :=
          mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
        _ = Real.exp (B - (Φ z).re) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hmax : ‖g w‖ ≤ 1 := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le hU hg hfrontg
    exact subset_closure hw
  have hresult : ‖h w‖ ≤ Real.exp (A + (Φ w).re) := by
    have hmax' : ‖h w‖ * Real.exp (-A - (Φ w).re) ≤ 1 := by
      simpa only [hnorm w] using hmax
    have hcancel : Real.exp (-A - (Φ w).re) * Real.exp (A + (Φ w).re) = 1 := by
      rw [← Real.exp_add]
      rw [show -A - (Φ w).re + (A + (Φ w).re) = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_right hmax'
      (Real.exp_pos (A + (Φ w).re)).le
    calc
      ‖h w‖ = ‖h w‖ *
          (Real.exp (-A - (Φ w).re) * Real.exp (A + (Φ w).re)) := by
            rw [hcancel, mul_one]
      _ = (‖h w‖ * Real.exp (-A - (Φ w).re)) *
          Real.exp (A + (Φ w).re) := by ring
      _ ≤ 1 * Real.exp (A + (Φ w).re) := hmul
      _ = Real.exp (A + (Φ w).re) := by ring
  have htarget : A + q * Real.cosh κ =
      A + B / c * (Real.cosh κ / Real.cosh (κ * R)) := by
    dsimp [q, c, d]
    field_simp [hc.ne', hd.ne']
  calc
    ‖h w‖ ≤ Real.exp (A + (Φ w).re) := hresult
    _ ≤ Real.exp (A + q * Real.cosh κ) :=
      Real.exp_le_exp.mpr (by linarith [hPhiUpper w hcenter])
    _ = Real.exp (A + B / c * (Real.cosh κ / Real.cosh (κ * R))) := by rw [htarget]

end Hilbert16.Separation
