import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # The real regular branch of a doubly exponential square -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Acceptance

open Filter Set
open scoped Topology

/-- The real branch of `K(S, x) = (1 + e^{-S}) x - e^{-S}` for `S = exp (exp t)`. -/
def doublyExponentialBranch (t : ℝ) : ℝ :=
  Real.exp (-Real.exp (Real.exp t)) / (1 + Real.exp (-Real.exp (Real.exp t)))

/-- Admitted: the real branch is smooth on the whole real line, so it is the real background
of reference backgrounds `ℝ → Space m` that are smooth everywhere, as the admission asks only
at real times. Source: `04-calculus.tex:795–811`. -/
theorem doublyExponential_branch_smooth : ContDiff ℝ (⊤ : ℕ∞) doublyExponentialBranch := by
  unfold doublyExponentialBranch
  have numerator : ContDiff ℝ (⊤ : ℕ∞) fun t : ℝ => Real.exp (-Real.exp (Real.exp t)) :=
    Real.contDiff_exp.comp (Real.contDiff_exp.comp Real.contDiff_exp).neg
  exact numerator.div (contDiff_const.add numerator) fun t => by positivity

/-- The real branch solves the square on the whole real line. -/
theorem doublyExponential_branch_root (t : ℝ) :
    (1 + Real.exp (-Real.exp (Real.exp t))) * doublyExponentialBranch t -
      Real.exp (-Real.exp (Real.exp t)) = 0 := by
  unfold doublyExponentialBranch
  have : (1 + Real.exp (-Real.exp (Real.exp t))) ≠ 0 := by positivity
  field_simp
  ring

/-- The unit `1 + e^{-S}` of the square vanishes at `z = log (log (iπ(2j+1)))` for every `j`.
Their imaginary parts tend to zero (`doublyExponential_zeros_approach_real`), so a holomorphic
test equal to the branch on a fixed strip would divide by zero there. The admission
reads no such test. Source: `04-calculus.tex:695–711,795–855`. -/
theorem doublyExponential_unit_zero (j : ℕ) :
    1 + Complex.exp (-Complex.exp (Complex.exp
      (Complex.log (Complex.log (Complex.I * Real.pi * (2 * j + 1)))))) = 0 := by
  set w : ℂ := Complex.I * Real.pi * (2 * j + 1) with hw
  have odd : w = ((2 * j + 1 : ℕ) : ℂ) * (Real.pi * Complex.I) := by
    rw [hw]; push_cast; ring
  have w_re : w.re = 0 := by rw [hw]; simp
  have w_im : w.im = Real.pi * (2 * j + 1) := by
    rw [hw]; simp
  have w_ne : w ≠ 0 := by
    intro h
    have zero : w.im = 0 := by rw [h]; simp
    have : (0 : ℝ) < Real.pi * (2 * j + 1) := by positivity
    linarith
  have log_ne : Complex.log w ≠ 0 := fun h => by
    have := Complex.exp_log w_ne
    rw [h, Complex.exp_zero] at this
    have := congrArg Complex.re this
    rw [w_re] at this
    simp at this
  rw [Complex.exp_log log_ne, Complex.exp_log w_ne, Complex.exp_neg, odd, Complex.exp_nat_mul,
    Complex.exp_pi_mul_I, Odd.neg_one_pow ⟨j, by ring⟩]
  norm_num

private theorem log_odd_imaginary (j : ℕ) : Complex.log (Complex.I * Real.pi * (2 * j + 1)) =
    ⟨Real.log (Real.pi * (2 * j + 1)), Real.pi / 2⟩ := by
  have pos : (0 : ℝ) < Real.pi * (2 * j + 1) := by positivity
  have e : Complex.I * Real.pi * (2 * j + 1) = ((Real.pi * (2 * j + 1) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  apply Complex.ext
  · rw [Complex.log_re, e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos pos]
  · rw [Complex.log_im, e, Complex.arg_real_mul _ pos, Complex.arg_I]

private theorem log_odd_imaginary_norm :
    Tendsto (fun j : ℕ => ‖Complex.log (Complex.I * Real.pi * (2 * j + 1))‖) atTop atTop := by
  have lin : Tendsto (fun j : ℕ => Real.pi * (2 * (j : ℝ) + 1)) atTop atTop :=
    Tendsto.const_mul_atTop Real.pi_pos
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  refine tendsto_atTop_mono (fun j => ?_) (Real.tendsto_log_atTop.comp lin)
  rw [log_odd_imaginary j]
  exact Complex.re_le_norm ⟨Real.log (Real.pi * (2 * j + 1)), Real.pi / 2⟩

/-- The unit zeros approach the real axis in every right half-strip.
Source: `04-calculus.tex:695–711,795–855`. -/
theorem doublyExponential_zeros_approach_real :
    Tendsto (fun j : ℕ => (Complex.log (Complex.log (Complex.I * Real.pi * (2 * j + 1)))).im)
      atTop (𝓝 0) := by
  have re_nonneg : ∀ j : ℕ, 0 ≤ Real.log (Real.pi * (2 * j + 1)) := by
    intro j
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ 2 * j + 1 := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    nlinarith [Real.pi_gt_three]
  have ratio : Tendsto (fun j : ℕ => Real.pi / 2 /
      ‖Complex.log (Complex.I * Real.pi * (2 * j + 1))‖) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop log_odd_imaginary_norm
  have arcsin := (Real.continuous_arcsin.tendsto 0).comp ratio
  rw [Real.arcsin_zero] at arcsin
  refine arcsin.congr fun j => ?_
  simp only [Function.comp_apply]
  rw [log_odd_imaginary j, Complex.log_im, Complex.arg_of_re_nonneg (re_nonneg j)]

/-- The real parts of the unit zeros diverge. Source: `04-calculus.tex:695–711,795–855`. -/
theorem doublyExponential_zeros_go_right :
    Tendsto (fun j : ℕ => (Complex.log (Complex.log (Complex.I * Real.pi * (2 * j + 1)))).re)
      atTop atTop := by
  exact (Real.tendsto_log_atTop.comp log_odd_imaginary_norm).congr fun j =>
    (Complex.log_re (Complex.log (Complex.I * Real.pi * (2 * j + 1)))).symm

/-- A fixed positive-width forward strip cannot have an exact holomorphic ordinary test for
the real branch. The analytic identity for the square would hold at one of its unit zeros.
Source: `04-calculus.tex:695–711,795–855`. -/
theorem doublyExponential_no_exact_strip (s w : ℝ) (hw : 0 < w) (f : ℂ → ℂ)
    (holomorphic : AnalyticOnNhd ℂ f {z : ℂ | s < z.re ∧ |z.im| < w})
    (real : ∀ t : ℝ, s < t → f t = (doublyExponentialBranch t : ℂ)) : False := by
  let strip : Set ℂ := {z : ℂ | s < z.re ∧ |z.im| < w}
  let coefficient (z : ℂ) := Complex.exp (-Complex.exp (Complex.exp z))
  let equation (z : ℂ) := (1 + coefficient z) * f z - coefficient z
  have connected : IsPreconnected strip := by
    have h := (((convex_Ioi s).linear_preimage Complex.reCLM.toLinearMap).inter
      ((convex_Ioo (-w) w).linear_preimage Complex.imCLM.toLinearMap)).isPreconnected
    convert h using 1
    ext z
    simp [strip, abs_lt]
  have analytic : AnalyticOnNhd ℂ equation strip := by
    intro z hz
    have c : AnalyticAt ℂ coefficient z :=
      (analyticAt_cexp.comp (analyticAt_cexp.comp analyticAt_cexp).neg)
    exact ((analyticAt_const.add c).mul (holomorphic z hz)).sub c
  have vanishes (t : ℝ) (ht : s < t) : equation t = 0 := by
    dsimp only [equation, coefficient]
    rw [real t ht, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    exact_mod_cast doublyExponential_branch_root t
  let x := s + 1
  have hx : s < x := by dsimp [x]; linarith
  have hxs : (x : ℂ) ∈ strip := by simpa [strip, hw] using hx
  have frequentlyZero : ∃ᶠ z in 𝓝[≠] (x : ℂ), equation z = 0 := by
    intro notOften
    have event : ∀ᶠ z in 𝓝 (x : ℂ), z ∈ ({(x : ℂ)}ᶜ : Set ℂ) → equation z ≠ 0 :=
      eventually_nhdsWithin_iff.mp notOften
    obtain ⟨δ, hδ, ball⟩ := Metric.eventually_nhds_iff.mp event
    let t := x + δ / 2
    have ht : x < t := by dsimp [t]; linarith
    have near : dist (t : ℂ) (x : ℂ) < δ := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (sub_pos.mpr ht)]
      dsimp [t]
      linarith
    exact ball near (by simpa using ht.ne') (vanishes t (hx.trans ht))
  have identically := analytic.eqOn_zero_of_preconnected_of_frequently_eq_zero connected hxs frequentlyZero
  obtain ⟨j, right, near⟩ := ((doublyExponential_zeros_go_right.eventually_gt_atTop s).and
    (doublyExponential_zeros_approach_real.eventually (Ioo_mem_nhds (neg_neg_of_pos hw) hw))).exists
  let z := Complex.log (Complex.log (Complex.I * Real.pi * (2 * j + 1)))
  have hz : z ∈ strip := ⟨right, abs_lt.mpr near⟩
  have wrong := identically hz
  change (1 + coefficient z) * f z - coefficient z = 0 at wrong
  have unit : 1 + coefficient z = 0 := doublyExponential_unit_zero j
  have value : coefficient z = -1 := by linear_combination unit
  rw [unit, zero_mul, value, sub_neg_eq_add, zero_add] at wrong
  exact one_ne_zero wrong

#print axioms doublyExponential_branch_smooth
#print axioms doublyExponential_branch_root
#print axioms doublyExponential_unit_zero
#print axioms doublyExponential_zeros_approach_real
#print axioms doublyExponential_zeros_go_right
#print axioms doublyExponential_no_exact_strip

end Hilbert16.CleanRoom.Acceptance
