import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
/-!
The capped positive gap in the independent free-path construction.
The anchor formula and logarithmic derivative are the explicit expressions
in §2, lines 310–321 and 427–443. The quotient derivative also applies
to complex continuations wherever the denominator is nonzero.
-/

open Set Filter
open scoped Topology

namespace Hilbert16.Separation

/-- A cap by the parallel sum of two inputs. -/
def cappedGap {𝕜 : Type*} [Field 𝕜] (x y : 𝕜) : 𝕜 := x * y / (x + y)

/-- The input that gives the specified gap at a fixed cap value. -/
def cappedGapInput {𝕜 : Type*} [Field 𝕜] (g y : 𝕜) : 𝕜 := g * y / (y - g)

theorem cappedGap_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < cappedGap x y :=
  div_pos (mul_pos hx hy) (add_pos hx hy)

theorem cappedGap_lt_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : cappedGap x y < x := by
  apply (div_lt_iff₀ (add_pos hx hy)).mpr
  nlinarith [sq_pos_of_pos hx]

theorem cappedGap_lt_right {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : cappedGap x y < y := by
  apply (div_lt_iff₀ (add_pos hx hy)).mpr
  nlinarith [sq_pos_of_pos hy]

/-- The cap is between half the smaller input and the smaller input. -/
theorem cappedGap_comparable_min {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    min x y / 2 ≤ cappedGap x y ∧ cappedGap x y ≤ min x y := by
  constructor
  · apply (le_div_iff₀ (add_pos hx hy)).mpr
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy]
      nlinarith [mul_le_mul_of_nonneg_left hxy hx.le]
    · rw [min_eq_right hyx]
      nlinarith [mul_le_mul_of_nonneg_left hyx hy.le]
  · exact le_min (cappedGap_lt_left hx hy).le (cappedGap_lt_right hx hy).le

/-- A gap strictly between zero and its cap has a positive anchor input. -/
theorem cappedGapInput_pos {g y : ℝ} (hg : 0 < g) (hgy : g < y) :
    0 < cappedGapInput g y :=
  div_pos (mul_pos hg (hg.trans hgy)) (sub_pos.mpr hgy)

/-- The source's anchor input interpolates the required gap exactly. -/
theorem cappedGap_anchor {g y : ℝ} (hg : 0 < g) (hgy : g < y) :
    cappedGap (cappedGapInput g y) y = g := by
  have hy : 0 < y := hg.trans hgy
  have hinput := cappedGapInput_pos hg hgy
  have hsum : cappedGapInput g y + y ≠ 0 := (add_pos hinput hy).ne'
  unfold cappedGap
  apply (div_eq_iff hsum).mpr
  unfold cappedGapInput
  field_simp [(sub_pos.mpr hgy).ne']
  ring

/-- The anchor input is unique among positive inputs. -/
theorem cappedGapInput_unique {g y x : ℝ} (hg : 0 < g) (hgy : g < y)
    (hx : 0 < x) (hcap : cappedGap x y = g) : x = cappedGapInput g y := by
  have hsum : x + y ≠ 0 := (add_pos hx (hg.trans hgy)).ne'
  have hmul : x * y = g * (x + y) := (div_eq_iff hsum).mp hcap
  apply (eq_div_iff (sub_pos.mpr hgy).ne').mpr
  nlinarith

/-- The anchor formula differs from the desired gap by the factor 1/(1−g/y). -/
theorem cappedGapInput_div {g y : ℝ} (hg : g ≠ 0) (hy : y ≠ 0) (hgy : y - g ≠ 0) :
    cappedGapInput g y / g = 1 / (1 - g / y) := by
  unfold cappedGapInput
  field_simp

/-- Anchor inputs are asymptotic to anchor gaps when the gaps are negligible
relative to their cap values. -/
theorem tendsto_cappedGapInput_div {ι : Type*} {l : Filter ι} {g y : ι → ℝ}
    (hg : ∀ᶠ t in l, 0 < g t) (hgy : ∀ᶠ t in l, g t < y t)
    (hratio : Tendsto (fun t => g t / y t) l (𝓝 0)) :
    Tendsto (fun t => cappedGapInput (g t) (y t) / g t) l (𝓝 1) := by
  have hone : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
  have hden : Tendsto (fun t => 1 - g t / y t) l (𝓝 1) := by
    simpa only [sub_zero] using hone.sub hratio
  have hlim : Tendsto (fun t => 1 / (1 - g t / y t)) l (𝓝 1) := by
    simpa only [one_div, inv_one] using hden.inv₀ one_ne_zero
  apply hlim.congr'
  filter_upwards [hg, hgy] with t hgt hgyt
  exact (cappedGapInput_div hgt.ne' (hgt.trans hgyt).ne' (sub_pos.mpr hgyt).ne').symm

/-- The actual quotient derivative for an exponentially advancing input and
a second input with logarithmic derivative L. This also applies over ℂ. -/
theorem hasDerivAt_cappedGap {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {x y : 𝕜 → 𝕜} {u L : 𝕜}
    (hx : HasDerivAt x (x u) u) (hy : HasDerivAt y (L * y u) u)
    (hsum : x u + y u ≠ 0) :
    HasDerivAt (fun t => cappedGap (x t) (y t))
      (cappedGap (x u) (y u) * ((y u + L * x u) / (x u + y u))) u := by
  convert (hx.fun_mul hy).fun_div (hx.fun_add hy) hsum using 1 <;> dsimp only [cappedGap]
  field_simp
  ring

/-- The logarithmic derivative in the capped-gap path formula. -/
theorem deriv_cappedGap_div {x y : ℝ → ℝ} {u L : ℝ}
    (hx : HasDerivAt x (x u) u) (hy : HasDerivAt y (L * y u) u)
    (hxpos : 0 < x u) (hypos : 0 < y u) :
    deriv (fun t => cappedGap (x t) (y t)) u / cappedGap (x u) (y u) =
      (1 + (x u / y u) * L) / (1 + x u / y u) := by
  rw [(hasDerivAt_cappedGap hx hy (add_pos hxpos hypos).ne').deriv]
  have hcap : cappedGap (x u) (y u) ≠ 0 := (cappedGap_pos hxpos hypos).ne'
  have hsum : x u + y u ≠ 0 := (add_pos hxpos hypos).ne'
  have hratio : 1 + x u / y u ≠ 0 := by positivity
  field_simp
  ring

/-- When L≥1, the logarithmic derivative lies between 1 and L. -/
theorem deriv_cappedGap_div_bounds {x y : ℝ → ℝ} {u L : ℝ}
    (hx : HasDerivAt x (x u) u) (hy : HasDerivAt y (L * y u) u)
    (hxpos : 0 < x u) (hypos : 0 < y u) (hL : 1 ≤ L) :
    1 ≤ deriv (fun t => cappedGap (x t) (y t)) u / cappedGap (x u) (y u) ∧
      deriv (fun t => cappedGap (x t) (y t)) u / cappedGap (x u) (y u) ≤ L := by
  rw [deriv_cappedGap_div hx hy hxpos hypos]
  have hr : 0 ≤ x u / y u := (div_pos hxpos hypos).le
  have hden : 0 < 1 + x u / y u := by positivity
  constructor
  · apply (le_div_iff₀ hden).mpr
    nlinarith
  · apply (div_le_iff₀ hden).mpr
    nlinarith

/-- In particular the actual capped gap advances at least as fast as itself. -/
theorem cappedGap_le_deriv {x y : ℝ → ℝ} {u L : ℝ}
    (hx : HasDerivAt x (x u) u) (hy : HasDerivAt y (L * y u) u)
    (hxpos : 0 < x u) (hypos : 0 < y u) (hL : 1 ≤ L) :
    cappedGap (x u) (y u) ≤ deriv (fun t => cappedGap (x t) (y t)) u := by
  have h := (deriv_cappedGap_div_bounds hx hy hxpos hypos hL).1
  simpa only [one_mul] using (le_div_iff₀ (cappedGap_pos hxpos hypos)).mp h

end Hilbert16.Separation

#print axioms Hilbert16.Separation.cappedGap_comparable_min
#print axioms Hilbert16.Separation.cappedGap_anchor
#print axioms Hilbert16.Separation.tendsto_cappedGapInput_div
#print axioms Hilbert16.Separation.hasDerivAt_cappedGap
#print axioms Hilbert16.Separation.deriv_cappedGap_div
#print axioms Hilbert16.Separation.deriv_cappedGap_div_bounds
