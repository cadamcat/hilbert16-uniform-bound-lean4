import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.CorrectedStrips
import Hilbert16.CleanRoom.Calculus.InterpolantStrips
import Hilbert16.CleanRoom.Calculus.PreparedNativeLineJets
import Hilbert16.CleanRoom.Calculus.VerticalInterpolation
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Strip tests through a second point on the vertical line of a first

A correction with real coefficients which vanishes at a point off the real line and at its mirror image takes any given
value at a second point of the same vertical line: its factor there is real and nonzero when the two heights differ in
size, and the value over the factor fixes the two coefficients. It decays like a Gaussian about the real part, so strip
tests corrected by it stay strip tests, keep their value at the first point and take the given value at the second.
Source: `03-separation.tex:78–91`; `04-calculus.tex:695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint
open scoped Topology

/-- The correction with real coefficients `α`, `β` about the vertical line through `u`, zero at `u ± i h`. -/
def secondCorrection (u h α β : ℝ) (z : ℂ) : ℂ :=
  ((z - u) ^ 2 + (h : ℂ) ^ 2) * ((α : ℂ) + (β : ℂ) * (z - u)) * Complex.exp (-(z - u) ^ 2)

theorem differentiable_secondCorrection (u h α β : ℝ) : Differentiable ℂ (secondCorrection u h α β) := by
  unfold secondCorrection
  fun_prop

theorem secondCorrection_star (u h α β : ℝ) (z : ℂ) :
    secondCorrection u h α β (star z) = star (secondCorrection u h α β z) := by
  simp only [secondCorrection, Complex.star_def, map_mul, map_add, map_sub, map_pow, map_neg, Complex.conj_ofReal,
    ← Complex.exp_conj]

/-- The correction vanishes at the first point. -/
theorem secondCorrection_first (u h α β : ℝ) : secondCorrection u h α β (u + Complex.I * h) = 0 := by
  unfold secondCorrection
  have e : ((u : ℂ) + Complex.I * h - u) ^ 2 + (h : ℂ) ^ 2 = 0 := by
    have : (u : ℂ) + Complex.I * h - u = Complex.I * h := by ring
    rw [this, mul_pow, Complex.I_sq]
    ring
  rw [e, zero_mul, zero_mul]

/-- The real factor of the correction at a second point of the vertical line. -/
def secondFactor (h h' : ℝ) : ℝ := (h ^ 2 - h' ^ 2) * Real.exp (h' ^ 2)

/-- The correction at a second point of the vertical line. -/
theorem secondCorrection_second (u h h' α β : ℝ) :
    secondCorrection u h α β (u + Complex.I * h') = (secondFactor h h' : ℂ) * ((α : ℂ) + Complex.I * (β * h' : ℝ)) := by
  unfold secondCorrection secondFactor
  have e : (u : ℂ) + Complex.I * h' - u = Complex.I * h' := by ring
  have sq : (Complex.I * (h' : ℂ)) ^ 2 = -((h' ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [e, sq, neg_neg, ← Complex.ofReal_exp]
  push_cast
  ring

/-- The first coefficient which gives a value at the second point. -/
def secondAlpha (h h' : ℝ) (D : ℂ) : ℝ := (D / (secondFactor h h' : ℂ)).re

/-- The second coefficient which gives a value at the second point. -/
def secondBeta (h h' : ℝ) (D : ℂ) : ℝ := (D / (secondFactor h h' : ℂ)).im / h'

theorem secondFactor_ne_zero {h h' : ℝ} (heights : h ^ 2 ≠ h' ^ 2) : secondFactor h h' ≠ 0 :=
  mul_ne_zero (sub_ne_zero.mpr heights) (Real.exp_pos _).ne'

/-- The coefficients give the value at the second point. -/
theorem secondCorrection_solve (u : ℝ) {h h' : ℝ} (heights : h ^ 2 ≠ h' ^ 2) (h'0 : h' ≠ 0) (D : ℂ) :
    secondCorrection u h (secondAlpha h h' D) (secondBeta h h' D) (u + Complex.I * h') = D := by
  rw [secondCorrection_second]
  have q0 : (secondFactor h h' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (secondFactor_ne_zero heights)
  have beta : secondBeta h h' D * h' = (D / (secondFactor h h' : ℂ)).im := by
    unfold secondBeta
    field_simp
  rw [beta]
  unfold secondAlpha
  rw [mul_comm Complex.I, Complex.re_add_im, mul_div_cancel₀ D q0]

/-- A polynomial factor is at most a multiple of half the Gaussian exponent. -/
theorem poly_le_exp_half (x : ℝ) : (x ^ 2 + 5) * (|x| + 2) ≤ 25 * Real.exp (x ^ 2 / 2) := by
  have s0 : 0 ≤ x ^ 2 / 2 := by positivity
  have q := Real.quadratic_le_exp_of_nonneg s0
  have abs_le : |x| ≤ x ^ 2 + 1 := by
    have h := sq_abs x
    nlinarith [abs_nonneg x, sq_nonneg (|x| - 1)]
  have step : (x ^ 2 + 5) * (|x| + 2) ≤ (x ^ 2 + 5) * (x ^ 2 + 3) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine step.trans ?_
  nlinarith [sq_nonneg (x ^ 2), sq_nonneg x]

/-- Gaussian decay of the correction on the strip of width two, for heights at most one. -/
theorem norm_secondCorrection_le (u : ℝ) {h : ℝ} (h1 : |h| ≤ 1) (α β : ℝ) {z : ℂ} (hz : |z.im| ≤ 2) :
    ‖secondCorrection u h α β z‖ ≤
      25 * Real.exp 4 * (|α| + |β|) * Real.exp (-(z.re - u) ^ 2 / 2) := by
  set x := z.re - u with hx
  have zu_re : (z - u).re = x := by simp [hx]
  have zu_im : (z - u).im = z.im := by simp
  have normzu : ‖z - (u : ℂ)‖ ≤ |x| + 2 := by
    calc ‖z - (u : ℂ)‖ ≤ |(z - u).re| + |(z - u).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ |x| + 2 := by rw [zu_re, zu_im]; linarith
  have sq_norm : ‖z - (u : ℂ)‖ ^ 2 ≤ x ^ 2 + 4 := by
    have e : ‖z - (u : ℂ)‖ ^ 2 = x ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, zu_re, zu_im]
      ring
    have : z.im ^ 2 ≤ 4 := by
      have := sq_abs z.im
      nlinarith [abs_nonneg z.im]
    linarith
  have hsq : h ^ 2 ≤ 1 := by
    have := sq_abs h
    nlinarith [abs_nonneg h]
  have first : ‖(z - u) ^ 2 + (h : ℂ) ^ 2‖ ≤ x ^ 2 + 5 := by
    calc ‖(z - u) ^ 2 + (h : ℂ) ^ 2‖ ≤ ‖(z - (u : ℂ)) ^ 2‖ + ‖(h : ℂ) ^ 2‖ := norm_add_le _ _
      _ = ‖z - (u : ℂ)‖ ^ 2 + h ^ 2 := by
          rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ x ^ 2 + 5 := by linarith
  have second : ‖(α : ℂ) + (β : ℂ) * (z - u)‖ ≤ (|α| + |β|) * (|x| + 2) := by
    calc ‖(α : ℂ) + (β : ℂ) * (z - u)‖ ≤ ‖(α : ℂ)‖ + ‖(β : ℂ)‖ * ‖z - (u : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul]
      _ = |α| + |β| * ‖z - (u : ℂ)‖ := by rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs]
      _ ≤ |α| * (|x| + 2) + |β| * (|x| + 2) := by
          have : |α| ≤ |α| * (|x| + 2) := le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg x])
          nlinarith [abs_nonneg β, norm_nonneg (z - (u : ℂ))]
      _ = (|α| + |β|) * (|x| + 2) := by ring
  have third : ‖Complex.exp (-(z - u) ^ 2)‖ ≤ Real.exp 4 * Real.exp (-x ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : (-(z - (u : ℂ)) ^ 2).re = z.im ^ 2 - x ^ 2 := by
      rw [Complex.neg_re, sq, Complex.mul_re, zu_re, zu_im]
      ring
    rw [this]
    have : z.im ^ 2 ≤ 4 := by
      have := sq_abs z.im
      nlinarith [abs_nonneg z.im]
    linarith
  have poly := poly_le_exp_half x
  have ab0 : 0 ≤ |α| + |β| := by positivity
  calc ‖secondCorrection u h α β z‖
      = ‖(z - u) ^ 2 + (h : ℂ) ^ 2‖ * ‖(α : ℂ) + (β : ℂ) * (z - u)‖ * ‖Complex.exp (-(z - u) ^ 2)‖ := by
        unfold secondCorrection
        rw [norm_mul, norm_mul]
    _ ≤ (x ^ 2 + 5) * ((|α| + |β|) * (|x| + 2)) * (Real.exp 4 * Real.exp (-x ^ 2)) := by
        gcongr
    _ = (|α| + |β|) * Real.exp 4 * ((x ^ 2 + 5) * (|x| + 2)) * Real.exp (-x ^ 2) := by ring
    _ ≤ (|α| + |β|) * Real.exp 4 * (25 * Real.exp (x ^ 2 / 2)) * Real.exp (-x ^ 2) := by
        gcongr
    _ = 25 * Real.exp 4 * (|α| + |β|) * Real.exp (-x ^ 2 / 2) := by
        rw [show -x ^ 2 / 2 = x ^ 2 / 2 + -x ^ 2 by ring, Real.exp_add]
        ring

#print axioms differentiable_secondCorrection
#print axioms secondCorrection_star
#print axioms secondCorrection_first
#print axioms secondCorrection_second
#print axioms secondCorrection_solve
#print axioms poly_le_exp_half
#print axioms norm_secondCorrection_le

/-- The corrections with given real coefficients about given vertical lines, zero at the first points, with heights at
most one and coefficients bounded by `B`. -/
def secondCorrections {r : ℕ} {κ : Type} (u h : κ → ℝ) (heights : ∀ a, |h a| ≤ 1) (α β : κ → Fin r → ℝ) (B : ℝ)
    (bounded : ∀ a j, |α a j| + |β a j| ≤ B) : StripCorrections r κ where
  value a z j := secondCorrection (u a) (h a) (α a j) (β a j) z
  entire _ _ := differentiable_secondCorrection _ _ _ _
  real _ z _ := secondCorrection_star _ _ _ _ z
  centre := u
  size a := 25 * Real.exp 4 * ∑ j, (|α a j| + |β a j|)
  size_nonneg _ := by positivity
  bound := 25 * Real.exp 4 * (r * B)
  size_le a := by
    have sum : ∑ j, (|α a j| + |β a j|) ≤ r * B := by
      refine (Finset.sum_le_sum fun j _ => bounded a j).trans ?_
      simp
    gcongr
  decay a j z hz := by
    refine (norm_secondCorrection_le (u a) (heights a) (α a j) (β a j) hz).trans ?_
    have single : |α a j| + |β a j| ≤ ∑ l, (|α a l| + |β a l|) :=
      Finset.single_le_sum (f := fun l => |α a l| + |β a l|) (fun _ _ => by positivity) (Finset.mem_univ j)
    gcongr

variable {r : ℕ} {c : Space r} {κ : Type}

/-- The difference which the correction pays at the second point. -/
def secondDefect (O : StripTests r c κ) (u h' : κ → ℝ) (target : κ → ComplexSpace r) (a : κ) : ComplexSpace r :=
  target a - O.value a (u a + Complex.I * h' a)

/-- Strip tests of width at most one through a second point on the vertical line of each first point. The corrected
tests keep their values at the first points `u + i h` and take the given targets at the second points `u + i h'`; the
corrections are those of `secondCorrections` with the coefficients of the defects.
Source: `03-separation.tex:78–91`; `04-calculus.tex:695–786`. -/
theorem secondPointStrips (O : StripTests r c κ) (narrow : O.width ≤ 1) (u h h' : κ → ℝ) (target : κ → ComplexSpace r)
    (heights : ∀ a, |h a| ≤ 1) (differ : ∀ a, h a ^ 2 ≠ h' a ^ 2) (off : ∀ a, h' a ≠ 0) {B : ℝ}
    (bounded : ∀ a j, |secondAlpha (h a) (h' a) (secondDefect O u h' target a j)| +
      |secondBeta (h a) (h' a) (secondDefect O u h' target a j)| ≤ B) :
    let ψ := secondCorrections u h heights (fun a j => secondAlpha (h a) (h' a) (secondDefect O u h' target a j))
      (fun a j => secondBeta (h a) (h' a) (secondDefect O u h' target a j)) B bounded
    (∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h a) = O.value a (u a + Complex.I * h a)) ∧
      ∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h' a) = target a := by
  intro ψ
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [correctedStrips_value]
    funext j
    simp only [Pi.add_apply]
    change _ + secondCorrection (u a) (h a) _ _ (u a + Complex.I * h a) = _
    rw [secondCorrection_first, add_zero]
  · rw [correctedStrips_value]
    funext j
    simp only [Pi.add_apply]
    change _ + secondCorrection (u a) (h a) _ _ (u a + Complex.I * h' a) = _
    rw [secondCorrection_solve (u a) (differ a) (off a)]
    unfold secondDefect
    simp

#print axioms secondPointStrips

/-! ### Coefficients from the derivatives on the vertical line -/

/-- A complex function along the vertical line through `u`. -/
theorem hasDerivAt_vertical {G : ℂ → ℂ} (u y : ℝ) (hG : DifferentiableAt ℂ G (u + Complex.I * y)) :
    HasDerivAt (fun s : ℝ => G (u + Complex.I * s)) (deriv G (u + Complex.I * y) * Complex.I) y := by
  have line : HasDerivAt (fun s : ℝ => (u : ℂ) + Complex.I * s) Complex.I y := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).const_add (u : ℂ)
    simpa using this
  exact hG.hasDerivAt.comp y line

/-- The derivative of the real part along the vertical line is the real part of `i` times the complex derivative, near
every point of an open set of differentiability. -/
theorem deriv_re_vertical_eventually {G : ℂ → ℂ} {V : Set ℂ} (opened : IsOpen V) (hG : DifferentiableOn ℂ G V)
    (u y : ℝ) (hy : (u : ℂ) + Complex.I * y ∈ V) :
    deriv (fun s : ℝ => (G (u + Complex.I * s)).re) =ᶠ[𝓝 y]
      fun s : ℝ => ((fun z => Complex.I * deriv G z) (u + Complex.I * s)).re := by
  have cont : Continuous fun s : ℝ => (u : ℂ) + Complex.I * s := by fun_prop
  have pre : IsOpen ((fun s : ℝ => (u : ℂ) + Complex.I * s) ⁻¹' V) := opened.preimage cont
  refine Filter.eventually_of_mem (pre.mem_nhds hy) fun s hs => ?_
  have d := hasDerivAt_vertical u s ((hG _ hs).differentiableAt (opened.mem_nhds hs))
  have r := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s d).deriv
  simp only [Function.comp_def, Complex.reCLM_apply] at r
  rw [r, mul_comm]

/-- The same for the imaginary part. -/
theorem deriv_im_vertical_eventually {G : ℂ → ℂ} {V : Set ℂ} (opened : IsOpen V) (hG : DifferentiableOn ℂ G V)
    (u y : ℝ) (hy : (u : ℂ) + Complex.I * y ∈ V) :
    deriv (fun s : ℝ => (G (u + Complex.I * s)).im) =ᶠ[𝓝 y]
      fun s : ℝ => ((fun z => Complex.I * deriv G z) (u + Complex.I * s)).im := by
  have cont : Continuous fun s : ℝ => (u : ℂ) + Complex.I * s := by fun_prop
  have pre : IsOpen ((fun s : ℝ => (u : ℂ) + Complex.I * s) ⁻¹' V) := opened.preimage cont
  refine Filter.eventually_of_mem (pre.mem_nhds hy) fun s hs => ?_
  have d := hasDerivAt_vertical u s ((hG _ hs).differentiableAt (opened.mem_nhds hs))
  have r := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s d).deriv
  simp only [Function.comp_def, Complex.imCLM_apply] at r
  rw [r, mul_comm]

#print axioms hasDerivAt_vertical
#print axioms deriv_re_vertical_eventually
#print axioms deriv_im_vertical_eventually

/-- The real part along the vertical line is differentiable where the function is. -/
theorem differentiableAt_re_vertical {G : ℂ → ℂ} (u y : ℝ) (hG : DifferentiableAt ℂ G (u + Complex.I * y)) :
    DifferentiableAt ℝ (fun s : ℝ => (G (u + Complex.I * s)).re) y :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_vertical u y hG)).differentiableAt

/-- The imaginary part along the vertical line is differentiable where the function is. -/
theorem differentiableAt_im_vertical {G : ℂ → ℂ} (u y : ℝ) (hG : DifferentiableAt ℂ G (u + Complex.I * y)) :
    DifferentiableAt ℝ (fun s : ℝ => (G (u + Complex.I * s)).im) y :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_vertical u y hG)).differentiableAt

/-- `i` times the derivative of a function analytic on an open set is analytic there. -/
theorem analyticOnNhd_I_deriv {G : ℂ → ℂ} {V : Set ℂ} (hG : AnalyticOnNhd ℂ G V) :
    AnalyticOnNhd ℂ (fun z => Complex.I * deriv G z) V :=
  fun z hz => analyticAt_const.mul (hG.deriv z hz)

/-- The norm of the next function of the iteration is that of the derivative. -/
theorem norm_I_deriv_I_deriv {G : ℂ → ℂ} {z : ℂ} (hG : DifferentiableAt ℂ (deriv G) z) :
    ‖deriv (fun w => Complex.I * deriv G w) z‖ = ‖deriv (deriv G) z‖ := by
  rw [deriv_const_mul _ hG, norm_mul, Complex.norm_I, one_mul]

/-- The second derivative of `i` times the derivative is `i` times the third derivative, in norm. -/
theorem norm_deriv_deriv_I_deriv {G : ℂ → ℂ} {V : Set ℂ} (opened : IsOpen V) (hG : AnalyticOnNhd ℂ G V) {z : ℂ}
    (hz : z ∈ V) : ‖deriv (deriv (fun w => Complex.I * deriv G w)) z‖ = ‖deriv (deriv (deriv G)) z‖ := by
  have e : deriv (fun w => Complex.I * deriv G w) =ᶠ[𝓝 z] fun w => Complex.I * deriv (deriv G) w := by
    filter_upwards [opened.mem_nhds hz] with w hw
    exact deriv_const_mul _ (hG.deriv w hw).differentiableAt
  rw [e.deriv_eq, deriv_const_mul _ (hG.deriv.deriv z hz).differentiableAt, norm_mul, Complex.norm_I, one_mul]

/-- The coefficients of the second correction are bounded by the second and third complex derivatives along the
vertical line, for a function real on the real axis with zeros at `u ± i h`.
Source: `04-calculus.tex:695–786`. -/
theorem secondCoefficients_le {F : ℂ → ℂ} {V : Set ℂ} (opened : IsOpen V) (analytic : AnalyticOnNhd ℂ F V)
    {u h h' M₂ M₃ : ℝ} (h0 : 0 < h) (differ : h ^ 2 ≠ h' ^ 2) (h'0 : h' ≠ 0)
    (segment : ∀ y ∈ Icc (min h' (-h)) (max h' h), (u : ℂ) + Complex.I * y ∈ V)
    (zero : F (u + Complex.I * h) = 0) (zeroMirror : F (u + Complex.I * (-h : ℝ)) = 0)
    (realAxis : (F (u + Complex.I * (0 : ℝ))).im = 0)
    (second : ∀ y ∈ Icc (min h' (-h)) (max h' h), ‖deriv (deriv F) (u + Complex.I * y)‖ ≤ M₂)
    (third : ∀ y ∈ Icc (min h' (-h)) (max h' h), ‖deriv (deriv (deriv F)) (u + Complex.I * y)‖ ≤ M₃) :
    |secondAlpha h h' (F (u + Complex.I * h'))| ≤ M₂ / 2 ∧
      |secondBeta h h' (F (u + Complex.I * h'))| ≤ M₃ / 6 := by
  set line : ℝ → ℂ := fun s => (u : ℂ) + Complex.I * s with hline
  have cont : Continuous line := by rw [hline]; fun_prop
  set U := line ⁻¹' V with hU
  have Uopen : IsOpen U := opened.preimage cont
  have sub : Icc (min h' (-h)) (max h' h) ⊆ U := fun y hy => segment y hy
  let G₁ : ℂ → ℂ := fun z => Complex.I * deriv F z
  let G₂ : ℂ → ℂ := fun z => Complex.I * deriv G₁ z
  let G₃ : ℂ → ℂ := fun z => Complex.I * deriv G₂ z
  have a₁ : AnalyticOnNhd ℂ G₁ V := analyticOnNhd_I_deriv analytic
  have a₂ : AnalyticOnNhd ℂ G₂ V := analyticOnNhd_I_deriv a₁
  have a₃ : AnalyticOnNhd ℂ G₃ V := analyticOnNhd_I_deriv a₂
  have dF (y : ℝ) (hy : y ∈ U) : DifferentiableAt ℂ F (line y) := (analytic _ hy).differentiableAt
  have d₁ (y : ℝ) (hy : y ∈ U) : DifferentiableAt ℂ G₁ (line y) := (a₁ _ hy).differentiableAt
  have d₂ (y : ℝ) (hy : y ∈ U) : DifferentiableAt ℂ G₂ (line y) := (a₂ _ hy).differentiableAt
  -- the real part: zeros at `± h`, second derivative the real part of `G₂`
  let ρ : ℝ → ℝ := fun s => (F (line s)).re
  have ρ₁ (y : ℝ) (hy : y ∈ U) : deriv ρ =ᶠ[𝓝 y] fun s => (G₁ (line s)).re :=
    deriv_re_vertical_eventually opened analytic.differentiableOn u y hy
  have ρ₂ (y : ℝ) (hy : y ∈ U) : deriv (fun s => (G₁ (line s)).re) =ᶠ[𝓝 y] fun s => (G₂ (line s)).re :=
    deriv_re_vertical_eventually opened a₁.differentiableOn u y hy
  have ρdiff : ∀ y ∈ U, DifferentiableAt ℝ ρ y ∧ DifferentiableAt ℝ (deriv ρ) y := fun y hy =>
    ⟨differentiableAt_re_vertical u y (dF y hy),
      (differentiableAt_re_vertical u y (d₁ y hy)).congr_of_eventuallyEq (ρ₁ y hy)⟩
  have ρbound : ∀ y ∈ Icc (min h' (-h)) (max h' h), |deriv (deriv ρ) y| ≤ M₂ := fun y hy => by
    rw [(ρ₁ y (sub hy)).deriv_eq, (ρ₂ y (sub hy)).eq_of_nhds]
    show |(G₂ (line y)).re| ≤ M₂
    refine (Complex.abs_re_le_norm _).trans ?_
    change ‖Complex.I * deriv G₁ (line y)‖ ≤ M₂
    rw [norm_mul, Complex.norm_I, one_mul, norm_I_deriv_I_deriv ((analytic.deriv) _ (sub hy)).differentiableAt]
    exact second y hy
  have ρm : ρ (-h) = 0 := by
    change (F (u + Complex.I * ((-h : ℝ) : ℂ))).re = 0
    rw [zeroMirror, Complex.zero_re]
  have ρp : ρ h = 0 := by
    change (F (u + Complex.I * (h : ℂ))).re = 0
    rw [zero, Complex.zero_re]
  have α := abs_le_of_two_zeros Uopen h0 sub ρdiff ρbound ρm ρp
  -- the imaginary part: zeros at `-h`, `0` and `h`, third derivative the imaginary part of `G₃`
  let φ : ℝ → ℝ := fun s => (F (line s)).im
  have φ₁ (y : ℝ) (hy : y ∈ U) : deriv φ =ᶠ[𝓝 y] fun s => (G₁ (line s)).im :=
    deriv_im_vertical_eventually opened analytic.differentiableOn u y hy
  have φ₂ (y : ℝ) (hy : y ∈ U) : deriv (fun s => (G₁ (line s)).im) =ᶠ[𝓝 y] fun s => (G₂ (line s)).im :=
    deriv_im_vertical_eventually opened a₁.differentiableOn u y hy
  have φ₃ (y : ℝ) (hy : y ∈ U) : deriv (fun s => (G₂ (line s)).im) =ᶠ[𝓝 y] fun s => (G₃ (line s)).im :=
    deriv_im_vertical_eventually opened a₂.differentiableOn u y hy
  have φ₁₂ (y : ℝ) (hy : y ∈ U) : deriv (deriv φ) =ᶠ[𝓝 y] fun s => (G₂ (line s)).im := by
    have e : deriv (deriv φ) =ᶠ[𝓝 y] deriv (fun s => (G₁ (line s)).im) := by
      filter_upwards [Uopen.mem_nhds hy] with s hs
      exact (φ₁ s hs).deriv_eq
    exact e.trans (φ₂ y hy)
  have φdiff : ∀ y ∈ U, DifferentiableAt ℝ φ y ∧ DifferentiableAt ℝ (deriv φ) y ∧
      DifferentiableAt ℝ (deriv (deriv φ)) y := fun y hy =>
    ⟨differentiableAt_im_vertical u y (dF y hy),
      (differentiableAt_im_vertical u y (d₁ y hy)).congr_of_eventuallyEq (φ₁ y hy),
      (differentiableAt_im_vertical u y (d₂ y hy)).congr_of_eventuallyEq (φ₁₂ y hy)⟩
  have φbound : ∀ y ∈ Icc (min h' (-h)) (max h' h), |deriv (deriv (deriv φ)) y| ≤ M₃ := fun y hy => by
    rw [(φ₁₂ y (sub hy)).deriv_eq, (φ₃ y (sub hy)).eq_of_nhds]
    show |(G₃ (line y)).im| ≤ M₃
    refine (Complex.abs_im_le_norm _).trans ?_
    change ‖Complex.I * deriv G₂ (line y)‖ ≤ M₃
    rw [norm_mul, Complex.norm_I, one_mul]
    change ‖deriv (fun w => Complex.I * deriv G₁ w) (line y)‖ ≤ M₃
    rw [norm_I_deriv_I_deriv ((a₁.deriv) _ (sub hy)).differentiableAt]
    change ‖deriv (deriv (fun w => Complex.I * deriv F w)) (line y)‖ ≤ M₃
    rw [norm_deriv_deriv_I_deriv opened analytic (sub hy)]
    exact third y hy
  have φm : φ (-h) = 0 := by
    change (F (u + Complex.I * ((-h : ℝ) : ℂ))).im = 0
    rw [zeroMirror, Complex.zero_im]
  have φ0 : φ 0 = 0 := realAxis
  have φp : φ h = 0 := by
    change (F (u + Complex.I * (h : ℂ))).im = 0
    rw [zero, Complex.zero_im]
  have β := abs_le_of_three_zeros Uopen h0 sub φdiff φbound φm φ0 φp
  have q0 : 0 < |secondFactor h h'| := abs_pos.mpr (secondFactor_ne_zero differ)
  have grow : 1 ≤ Real.exp (h' ^ 2) := Real.one_le_exp (sq_nonneg h')
  constructor
  · unfold secondAlpha
    rw [Complex.div_ofReal_re, abs_div, div_le_iff₀ q0]
    change |ρ h'| ≤ M₂ / 2 * |secondFactor h h'|
    refine α.trans ?_
    have M₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (second h' ⟨min_le_left _ _, le_max_left _ _⟩)
    unfold secondFactor
    rw [show (h' - h) * (h' + h) = -(h ^ 2 - h' ^ 2) by ring, abs_neg, abs_mul (h ^ 2 - h' ^ 2),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg _) grow) (by linarith)
  · unfold secondBeta
    rw [Complex.div_ofReal_im, abs_div, abs_div, div_div, div_le_iff₀ (mul_pos q0 (abs_pos.mpr h'0))]
    change |φ h'| ≤ M₃ / 6 * (|secondFactor h h'| * |h'|)
    refine β.trans ?_
    have M₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (third h' ⟨min_le_left _ _, le_max_left _ _⟩)
    unfold secondFactor
    rw [abs_mul, abs_of_pos (Real.exp_pos _), show h' ^ 3 - h ^ 2 * h' = -((h ^ 2 - h' ^ 2) * h') by ring, abs_neg,
      abs_mul]
    have := abs_nonneg (h ^ 2 - h' ^ 2)
    have := abs_nonneg h'
    have : |h ^ 2 - h' ^ 2| * |h'| ≤ |h ^ 2 - h' ^ 2| * Real.exp (h' ^ 2) * |h'| := by
      nlinarith [mul_nonneg (abs_nonneg (h ^ 2 - h' ^ 2)) (abs_nonneg h')]
    nlinarith

#print axioms secondCoefficients_le

/-! ### Derivatives of strip tests near the real line -/

/-- The complex derivative of order `p` of a strip test at a small height is at most its real jet of order `p` at the
real part plus a multiple of the height, by the estimates of Cauchy on the strip.
Source: `04-calculus.tex:46–57,745–786`. -/
theorem norm_iteratedDeriv_strip_le (O : StripTests r c κ) (a : κ) (j : Fin r) (p : ℕ) (u : ℝ) {v : ℝ}
    (near : |v| ≤ O.width / 4) {B : ℝ} (bounded : ∀ z ∈ interpolationStrip O.width, ‖O.value a z‖ ≤ B) :
    ‖iteratedDeriv p (fun z => O.value a z j) ((u : ℂ) + Complex.I * v)‖ ≤
      ‖realJet p (fun t => (O.reference a t j : ℂ)) u‖ + (p + 1).factorial * B / (O.width / 2) ^ (p + 1) * |v| := by
  have w0 := O.width_positive
  have openU : IsOpen (interpolationStrip O.width) := by
    change IsOpen {z : ℂ | |z.im| < O.width}
    exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have analytic : AnalyticOnNhd ℂ (fun z => O.value a z j) (interpolationStrip O.width) := by
    have h := (O.test 0 a).holomorphic
    rw [O.test_value, O.test_domain] at h
    exact fun z hz => (analyticAt_pi_iff.mp (h z hz)) j
  have hit : (u : ℂ) + Complex.I * (v : ℂ) ∈ interpolationStrip O.width := by
    change |((u : ℂ) + Complex.I * v).im| < O.width
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]
    linarith
  rw [← norm_verticalJet_eq_complexJet openU analytic p hit]
  have taylor := stripTests_verticalTaylor O a j p u near bounded p le_rfl
  have poly : ‖realJet p (realTaylor p (fun t => (O.reference a t j : ℂ)) u) v‖ =
      ‖realJet p (fun t => (O.reference a t j : ℂ)) u‖ := by
    rw [Hilbert16.OneRateLayers.PathSupply.realJet_realTaylor, show p + 1 - p = 1 by omega, Finset.sum_range_one]
    simp [norm_mul, norm_pow, Complex.norm_I]
  rw [show p + 1 - p = 1 by omega, pow_one] at taylor
  calc ‖realJet p (fun s : ℝ => O.value a ((u : ℂ) + Complex.I * s) j) v‖
      ≤ ‖realJet p (realTaylor p (fun t => (O.reference a t j : ℂ)) u) v‖ +
          ‖realJet p (fun s : ℝ => O.value a ((u : ℂ) + Complex.I * s) j) v -
            realJet p (realTaylor p (fun t => (O.reference a t j : ℂ)) u) v‖ := norm_le_insert' _ _
    _ ≤ _ := by rw [poly]; gcongr

#print axioms norm_iteratedDeriv_strip_le

/-! ### Coefficients from the defect alone -/

/-- The factor is at least the difference of the squared heights in size. -/
theorem abs_sq_sub_le_abs_secondFactor (h h' : ℝ) : |h ^ 2 - h' ^ 2| ≤ |secondFactor h h'| := by
  unfold secondFactor
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (sq_nonneg h'))

/-- The first coefficient is at most the defect over the difference of the squared heights. -/
theorem abs_secondAlpha_le (h h' : ℝ) (D : ℂ) : |secondAlpha h h' D| ≤ ‖D‖ / |h ^ 2 - h' ^ 2| := by
  unfold secondAlpha
  rw [Complex.div_ofReal_re, abs_div]
  rcases eq_or_ne (h ^ 2 - h' ^ 2) 0 with z | z
  · have : secondFactor h h' = 0 := by unfold secondFactor; rw [z, zero_mul]
    rw [this, z]
    simp
  · exact div_le_div₀ (norm_nonneg _) (Complex.abs_re_le_norm _) (abs_pos.mpr z)
      (abs_sq_sub_le_abs_secondFactor h h')

/-- The second coefficient is at most the defect over the difference of the squared heights and the second height. -/
theorem abs_secondBeta_le (h h' : ℝ) (D : ℂ) :
    |secondBeta h h' D| ≤ ‖D‖ / (|h ^ 2 - h' ^ 2| * |h'|) := by
  unfold secondBeta
  rw [Complex.div_ofReal_im, abs_div, abs_div, div_div]
  rcases eq_or_ne ((h ^ 2 - h' ^ 2) * h') 0 with z | z
  · rcases mul_eq_zero.mp z with z | z
    · have : secondFactor h h' = 0 := by unfold secondFactor; rw [z, zero_mul]
      rw [this, z]
      simp
    · rw [z]
      simp
  · have pos : 0 < |h ^ 2 - h' ^ 2| * |h'| := by
      rw [← abs_mul]
      exact abs_pos.mpr z
    refine div_le_div₀ (norm_nonneg _) (Complex.abs_im_le_norm _) pos ?_
    exact mul_le_mul_of_nonneg_right (abs_sq_sub_le_abs_secondFactor h h') (abs_nonneg _)

#print axioms abs_secondAlpha_le
#print axioms abs_secondBeta_le

/-! ### The defect at the second point from the Taylor comparisons -/

/-- A term of order at least `J + 1` of a Taylor continuation at height at most one. -/
theorem norm_taylorTerm_le {ref : ℝ → ℂ} {u v B : ℝ} {J h : ℕ} (hv : |v| ≤ 1) (hh : J + 1 ≤ h)
    (jet : ‖realJet h ref u‖ ≤ B) :
    ‖(Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h ref u‖ ≤ B * |v| ^ (J + 1) := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans jet
  rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  have f1 : (1 : ℝ) ≤ h.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero h)
  have pw : |v| ^ h ≤ |v| ^ (J + 1) := pow_le_pow_of_le_one (abs_nonneg _) hv hh
  calc |v| ^ h / (h.factorial : ℝ) * ‖realJet h ref u‖ ≤ |v| ^ (J + 1) * B := by
        refine mul_le_mul ((div_le_self (by positivity) f1).trans pw) jet (norm_nonneg _) (by positivity)
    _ = B * |v| ^ (J + 1) := mul_comm _ _

/-- Two values within their Taylor errors of continuations of real jets which agree up to the order `J` differ by a
multiple of the height to the power `J + 1`. -/
theorem norm_sub_le_of_taylor {f g : ℂ} (refF refG : ℝ → ℂ) {u v B Cf Cg : ℝ} {J M : ℕ} (JM : J ≤ M)
    (hv : |v| ≤ 1) (Cf0 : 0 ≤ Cf) (Cg0 : 0 ≤ Cg)
    (same : ∀ e ≤ J, realJet e refG u = realJet e refF u) (jets : ∀ e ≤ M, ‖realJet e refF u‖ ≤ B)
    (hf : ‖f - realTaylor M refF u v‖ ≤ Cf * |v| ^ (M + 1))
    (hg : ‖g - realTaylor J refG u v‖ ≤ Cg * |v| ^ (J + 1)) :
    ‖f - g‖ ≤ (Cf + Cg + (M + 1) * B) * |v| ^ (J + 1) := by
  have B0 : 0 ≤ B := (norm_nonneg _).trans (jets 0 (Nat.zero_le _))
  have v0 : 0 ≤ |v| ^ (J + 1) := by positivity
  have split : realTaylor M refF u v = realTaylor J refG u v +
      ∑ h ∈ Finset.Ico (J + 1) (M + 1), (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h refF u := by
    unfold realTaylor
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : J + 1 ≤ M + 1)]
    congr 1
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [same h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hh))]
  have tail : ‖∑ h ∈ Finset.Ico (J + 1) (M + 1), (Complex.I * (v : ℂ)) ^ h / (h.factorial : ℂ) * realJet h refF u‖ ≤
      (M + 1) * B * |v| ^ (J + 1) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun h hh => norm_taylorTerm_le hv (Finset.mem_Ico.mp hh).1
      (jets h (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hh).2))).trans ?_
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : ((M + 1 - (J + 1) : ℕ) : ℝ) ≤ M + 1 := by
      have : M + 1 - (J + 1) ≤ M + 1 := Nat.sub_le _ _
      exact_mod_cast this
    nlinarith [mul_nonneg B0 v0]
  have fM : Cf * |v| ^ (M + 1) ≤ Cf * |v| ^ (J + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hv (by omega)) Cf0
  calc ‖f - g‖ = ‖(f - realTaylor M refF u v) + (realTaylor M refF u v - realTaylor J refG u v) -
        (g - realTaylor J refG u v)‖ := by congr 1; ring
    _ ≤ ‖f - realTaylor M refF u v‖ + ‖realTaylor M refF u v - realTaylor J refG u v‖ +
        ‖g - realTaylor J refG u v‖ := (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ Cf * |v| ^ (J + 1) + (M + 1) * B * |v| ^ (J + 1) + Cg * |v| ^ (J + 1) := by
        have middle : ‖realTaylor M refF u v - realTaylor J refG u v‖ ≤ (M + 1) * B * |v| ^ (J + 1) := by
          rw [split, add_sub_cancel_left]
          exact tail
        linarith [hf.trans fM]
    _ = (Cf + Cg + (M + 1) * B) * |v| ^ (J + 1) := by ring

#print axioms norm_taylorTerm_le
#print axioms norm_sub_le_of_taylor

/-! ### Sizes of the corrections -/

/-- With the second height apart from the first relative to its square, both coefficients are at most twice the defect
over the separation and the cube of the second height. -/
theorem secondCoefficients_le_of_apart {h h' c : ℝ} (c0 : 0 < c) (h'1 : |h'| ≤ 1) (h'0 : h' ≠ 0)
    (apart : c * h' ^ 2 ≤ |h ^ 2 - h' ^ 2|) (D : ℂ) :
    |secondAlpha h h' D| + |secondBeta h h' D| ≤ 2 * ‖D‖ / (c * |h'| ^ 3) := by
  have a0 : 0 < |h'| := abs_pos.mpr h'0
  have cube : |h'| ^ 3 ≤ h' ^ 2 := by
    rw [← sq_abs]
    calc |h'| ^ 3 = |h'| ^ 2 * |h'| := by ring
      _ ≤ |h'| ^ 2 * 1 := mul_le_mul_of_nonneg_left h'1 (by positivity)
      _ = |h'| ^ 2 := mul_one _
  have den : 0 < c * |h'| ^ 3 := by positivity
  have α : |secondAlpha h h' D| ≤ ‖D‖ / (c * |h'| ^ 3) := by
    refine (abs_secondAlpha_le h h' D).trans ?_
    exact div_le_div_of_nonneg_left (norm_nonneg _) den
      ((mul_le_mul_of_nonneg_left cube c0.le).trans apart)
  have β : |secondBeta h h' D| ≤ ‖D‖ / (c * |h'| ^ 3) := by
    refine (abs_secondBeta_le h h' D).trans ?_
    refine div_le_div_of_nonneg_left (norm_nonneg _) den ?_
    calc c * |h'| ^ 3 = c * h' ^ 2 * |h'| := by rw [← sq_abs]; ring
      _ ≤ |h ^ 2 - h' ^ 2| * |h'| := mul_le_mul_of_nonneg_right apart (abs_nonneg _)
  calc |secondAlpha h h' D| + |secondBeta h h' D| ≤ ‖D‖ / (c * |h'| ^ 3) + ‖D‖ / (c * |h'| ^ 3) := add_le_add α β
    _ = 2 * ‖D‖ / (c * |h'| ^ 3) := by ring

/-- A defect of order the second height to the power `p + 3` gives coefficients of order its power `p`. -/
theorem secondCoefficients_le_pow {h h' c K : ℝ} {p : ℕ} (c0 : 0 < c) (h'1 : |h'| ≤ 1) (h'0 : h' ≠ 0)
    (apart : c * h' ^ 2 ≤ |h ^ 2 - h' ^ 2|) {D : ℂ} (defect : ‖D‖ ≤ K * |h'| ^ (p + 3)) :
    |secondAlpha h h' D| + |secondBeta h h' D| ≤ 2 * K / c * |h'| ^ p := by
  have a0 : 0 < |h'| := abs_pos.mpr h'0
  refine (secondCoefficients_le_of_apart c0 h'1 h'0 apart D).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc 2 * ‖D‖ ≤ 2 * (K * |h'| ^ (p + 3)) := by linarith
    _ = 2 * K / c * |h'| ^ p * (c * |h'| ^ 3) := by field_simp; ring

/-- With the second height apart from the first relative to its power `s`, both coefficients are at most twice the defect
over the separation and the power `s + 1` of the second height. -/
theorem secondCoefficients_le_of_apartPow {h h' c : ℝ} {s : ℕ} (c0 : 0 < c) (h'1 : |h'| ≤ 1) (h'0 : h' ≠ 0)
    (apart : c * |h'| ^ s ≤ |h ^ 2 - h' ^ 2|) (D : ℂ) :
    |secondAlpha h h' D| + |secondBeta h h' D| ≤ 2 * ‖D‖ / (c * |h'| ^ (s + 1)) := by
  have a0 : 0 < |h'| := abs_pos.mpr h'0
  have step : |h'| ^ (s + 1) ≤ |h'| ^ s := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) h'1
  have den : 0 < c * |h'| ^ (s + 1) := by positivity
  have α : |secondAlpha h h' D| ≤ ‖D‖ / (c * |h'| ^ (s + 1)) := by
    refine (abs_secondAlpha_le h h' D).trans ?_
    exact div_le_div_of_nonneg_left (norm_nonneg _) den
      ((mul_le_mul_of_nonneg_left step c0.le).trans apart)
  have β : |secondBeta h h' D| ≤ ‖D‖ / (c * |h'| ^ (s + 1)) := by
    refine (abs_secondBeta_le h h' D).trans ?_
    refine div_le_div_of_nonneg_left (norm_nonneg _) den ?_
    calc c * |h'| ^ (s + 1) = c * |h'| ^ s * |h'| := by rw [pow_succ]; ring
      _ ≤ |h ^ 2 - h' ^ 2| * |h'| := mul_le_mul_of_nonneg_right apart (abs_nonneg _)
  calc |secondAlpha h h' D| + |secondBeta h h' D| ≤ ‖D‖ / (c * |h'| ^ (s + 1)) + ‖D‖ / (c * |h'| ^ (s + 1)) :=
        add_le_add α β
    _ = 2 * ‖D‖ / (c * |h'| ^ (s + 1)) := by ring

/-- A defect of order the second height to the power `p + s + 1`, with the heights apart relative to the power `s`,
gives coefficients of order its power `p`. -/
theorem secondCoefficients_le_powOf {h h' c K : ℝ} {s p : ℕ} (c0 : 0 < c) (h'1 : |h'| ≤ 1) (h'0 : h' ≠ 0)
    (apart : c * |h'| ^ s ≤ |h ^ 2 - h' ^ 2|) {D : ℂ} (defect : ‖D‖ ≤ K * |h'| ^ (p + s + 1)) :
    |secondAlpha h h' D| + |secondBeta h h' D| ≤ 2 * K / c * |h'| ^ p := by
  have a0 : 0 < |h'| := abs_pos.mpr h'0
  refine (secondCoefficients_le_of_apartPow c0 h'1 h'0 apart D).trans ?_
  rw [div_le_iff₀ (by positivity)]
  calc 2 * ‖D‖ ≤ 2 * (K * |h'| ^ (p + s + 1)) := by linarith
    _ = 2 * K / c * |h'| ^ p * (c * |h'| ^ (s + 1)) := by
        field_simp
        rw [mul_assoc, ← pow_add, show p + (s + 1) = p + s + 1 by omega]

/-- Sizes of a sequence which tend to zero are at most one vanishing modulus of any centres. -/
theorem exists_modulus_of_tendsto (centre size : ℕ → ℝ) (nonneg : ∀ q, 0 ≤ size q)
    (small : Tendsto size atTop (𝓝 0)) : ∃ modulus : VanishingModulus, ∀ q, size q ≤ modulus.value (centre q) := by
  classical
  obtain ⟨C, hC⟩ := small.bddAbove_range
  let f : ℕ → ℝ → ℝ := fun q u => if centre q = u then size q else 0
  obtain ⟨modulus, under⟩ := exists_familyModulus f
    (fun q u => by simp only [f]; split_ifs; exacts [nonneg q, le_rfl]) (max C 0)
    (fun q u => by
      simp only [f]
      split_ifs
      · exact (hC ⟨q, rfl⟩).trans (le_max_left _ _)
      · exact le_max_right _ _)
    (fun ε ε0 => by
      obtain ⟨N, late⟩ := eventually_atTop.mp (small.eventually (ge_mem_nhds ε0))
      refine ⟨1 + ∑ q ∈ Finset.range N, |centre q|, fun q u after => ?_⟩
      simp only [f]
      split_ifs with on
      · refine late q (not_lt.mp fun early => ?_)
        have : |centre q| ≤ ∑ q ∈ Finset.range N, |centre q| :=
          Finset.single_le_sum (f := fun q => |centre q|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr early)
        rw [← on] at after
        linarith [le_abs_self (centre q)]
      · exact ε0.le)
  exact ⟨modulus, fun q => by simpa [f] using under q (centre q)⟩

/-- Corrections of a sequence whose sizes tend to zero are small on every window about any anchors. -/
theorem StripCorrections.small_of_tendsto {r : ℕ} (ψ : StripCorrections r ℕ) (anchor : ℕ → ℝ)
    (tends : Tendsto ψ.size atTop (𝓝 0)) :
    ∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |ψ.centre a - anchor a| ≤ L →
      ψ.size a ≤ modulus.value (ψ.centre a) := by
  obtain ⟨modulus, under⟩ := exists_modulus_of_tendsto ψ.centre ψ.size ψ.size_nonneg tends
  exact fun _ => ⟨modulus, fun a _ => under a⟩

#print axioms secondCoefficients_le_of_apart
#print axioms secondCoefficients_le_pow
#print axioms secondCoefficients_le_powOf
#print axioms exists_modulus_of_tendsto
#print axioms StripCorrections.small_of_tendsto

/-- Strip tests along a sequence through second points of heights tending to zero, apart from the first heights
relative to their squares, with defects of order the second height to a power past the cube: the corrected tests keep
their values at the first points, take the targets at the second points and stay slow about the same anchors.
Source: `03-separation.tex:78–91`; `04-calculus.tex:46–57,695–786`. -/
theorem secondPointStrips_slow (O : StripTests r c ℕ) (narrow : O.width ≤ 1) (u h h' : ℕ → ℝ)
    (target : ℕ → ComplexSpace r) {anchor : ℕ → ℝ} (slow : O.SlowAbout anchor O.start)
    (heights : ∀ a, |h a| ≤ 1) (heights' : ∀ a, |h' a| ≤ 1) (off : ∀ a, h' a ≠ 0) {sep K : ℝ} {p : ℕ}
    (sep0 : 0 < sep) (K0 : 0 ≤ K) (p0 : 0 < p) (apart : ∀ a, sep * h' a ^ 2 ≤ |h a ^ 2 - h' a ^ 2|)
    (defect : ∀ a j, ‖secondDefect O u h' target a j‖ ≤ K * |h' a| ^ (p + 3))
    (vanish : Tendsto h' atTop (𝓝 0)) :
    ∃ ψ : StripCorrections r ℕ, ψ.centre = u ∧
      (∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h a) = O.value a (u a + Complex.I * h a)) ∧
      (∀ a, (correctedStrips O ψ narrow).value a (u a + Complex.I * h' a) = target a) ∧
      (correctedStrips O ψ narrow).SlowAbout anchor (correctedStrips O ψ narrow).start := by
  have coefficient (a : ℕ) (j : Fin r) :
      |secondAlpha (h a) (h' a) (secondDefect O u h' target a j)| +
        |secondBeta (h a) (h' a) (secondDefect O u h' target a j)| ≤ 2 * K / sep * |h' a| ^ p :=
    secondCoefficients_le_pow sep0 (heights' a) (off a) (apart a) (defect a j)
  have bounded (a : ℕ) (j : Fin r) :
      |secondAlpha (h a) (h' a) (secondDefect O u h' target a j)| +
        |secondBeta (h a) (h' a) (secondDefect O u h' target a j)| ≤ 2 * K / sep := by
    refine (coefficient a j).trans ?_
    have : |h' a| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _) (heights' a)
    have : 0 ≤ 2 * K / sep := by positivity
    nlinarith
  have differ (a : ℕ) : h a ^ 2 ≠ h' a ^ 2 := by
    intro same
    have pos : 0 < sep * h' a ^ 2 := mul_pos sep0 (pow_pos (abs_pos.mpr (off a)) 2 |>.trans_eq (sq_abs _))
    have := apart a
    rw [same, sub_self, abs_zero] at this
    linarith
  obtain ⟨first, second⟩ := secondPointStrips O narrow u h h' target heights differ off bounded
  set ψ := secondCorrections u h heights (fun a j => secondAlpha (h a) (h' a) (secondDefect O u h' target a j))
      (fun a j => secondBeta (h a) (h' a) (secondDefect O u h' target a j)) (2 * K / sep) bounded with hψ
  refine ⟨ψ, rfl, first, second, slowAbout_correctedStrips narrow slow (ψ.small_of_tendsto anchor ?_)⟩
  have power : Tendsto (fun a => 25 * Real.exp 4 * (r * (2 * K / sep * |h' a| ^ p))) atTop (𝓝 0) := by
    have : Tendsto (fun a => |h' a| ^ p) atTop (𝓝 0) := by
      simpa [zero_pow p0.ne'] using (vanish.abs.pow p)
    simpa using ((this.const_mul (2 * K / sep)).const_mul (r : ℝ)).const_mul (25 * Real.exp 4)
  refine squeeze_zero (fun a => ψ.size_nonneg a) (fun a => ?_) power
  change 25 * Real.exp 4 * ∑ j, (|secondAlpha (h a) (h' a) (secondDefect O u h' target a j)| +
    |secondBeta (h a) (h' a) (secondDefect O u h' target a j)|) ≤ _
  gcongr
  refine (Finset.sum_le_sum fun j _ => coefficient a j).trans ?_
  simp

#print axioms secondPointStrips_slow

/-- The value of a strip test at a point of small height differs from a value within its Taylor error of a real
reference whose jets agree with the strip's up to the order `J` by a multiple of the height to the power `J + 1`. -/
theorem norm_sub_strip_le (O : StripTests r c κ) (a : κ) (j : Fin r) {f : ℂ} (refF : ℝ → ℂ) {u v B Bs Cf : ℝ}
    {J M : ℕ} (JM : J ≤ M) (hv : |v| ≤ 1) (near : |v| ≤ O.width / 4) (Cf0 : 0 ≤ Cf)
    (bounded : ∀ z ∈ interpolationStrip O.width, ‖O.value a z‖ ≤ Bs)
    (same : ∀ e ≤ J, realJet e (fun t => (O.reference a t j : ℂ)) u = realJet e refF u)
    (jets : ∀ e ≤ M, ‖realJet e refF u‖ ≤ B) (hf : ‖f - realTaylor M refF u v‖ ≤ Cf * |v| ^ (M + 1)) :
    ‖f - O.value a ((u : ℂ) + Complex.I * v) j‖ ≤
      (Cf + (J + 1).factorial * Bs / (O.width / 2) ^ (J + 1) + (M + 1) * B) * |v| ^ (J + 1) := by
  have w0 := O.width_positive
  have Bs0 : 0 ≤ Bs := (norm_nonneg _).trans (bounded 0 (by
    change |(0 : ℂ).im| < O.width
    simpa using w0))
  have hg := stripTests_verticalTaylor O a j J u near bounded 0 (Nat.zero_le _)
  simp only [realJet, Function.iterate_zero, id, Nat.sub_zero] at hg
  exact norm_sub_le_of_taylor refF (fun t => (O.reference a t j : ℂ)) JM hv Cf0 (by positivity) same jets hf hg

#print axioms norm_sub_strip_le

end Hilbert16.CleanRoom
