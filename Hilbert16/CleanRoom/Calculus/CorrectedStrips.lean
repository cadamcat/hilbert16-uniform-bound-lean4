import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.InterpolantStrips
import Hilbert16.CleanRoom.Calculus.JetStrips
import Hilbert16.CleanRoom.Calculus.VerticalJetCorrection
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
/-! # Strip tests with entire corrections

An entire correction which is real on the real line and decays like a Gaussian about a centre, on the strip of
width two, has all its derivatives bounded on the unit strip by the estimates of Cauchy, with the same decay. Added
to a family of strip tests of width at most one it gives strip tests again.
Source: `04-calculus.tex:695–786`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply
open scoped Topology ContDiff

/-- The real jets of an entire function along the real line are its complex derivatives. -/
theorem realJet_ofReal_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (k : ℕ) (t : ℝ) :
    realJet k (fun s : ℝ => f s) t = iteratedDeriv k f t := by
  unfold realJet
  rw [← iteratedDeriv_eq_iterate, iteratedDeriv_ofReal_of_differentiable hf k]

/-- Cauchy estimates of an entire function with Gaussian decay on the strip of width two. -/
theorem norm_iteratedDeriv_le_gauss {f : ℂ → ℂ} (hf : Differentiable ℂ f) {S c : ℝ} (S0 : 0 ≤ S)
    (decay : ∀ w : ℂ, |w.im| ≤ 2 → ‖f w‖ ≤ S * Real.exp (-(w.re - c) ^ 2 / 2)) (k : ℕ) {z : ℂ}
    (hz : |z.im| ≤ 1) :
    ‖iteratedDeriv k f z‖ ≤ k.factorial * S * Real.exp (1 / 2 - (z.re - c) ^ 2 / 4) := by
  have hC : ∀ w ∈ sphere z 1, ‖f w‖ ≤ S * Real.exp (1 / 2 - (z.re - c) ^ 2 / 4) := by
    intro w hw
    have d : ‖w - z‖ = 1 := mem_sphere_iff_norm.mp hw
    have im' : |w.im - z.im| ≤ 1 := by
      have := Complex.abs_im_le_norm (w - z)
      rwa [Complex.sub_im, d] at this
    have re' : |w.re - z.re| ≤ 1 := by
      have := Complex.abs_re_le_norm (w - z)
      rwa [Complex.sub_re, d] at this
    have im : |w.im| ≤ 2 := by
      have := abs_sub_abs_le_abs_sub w.im z.im
      linarith
    refine (decay w im).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) S0)
    have sq : (w.re - z.re) ^ 2 ≤ 1 := by nlinarith [abs_nonneg (w.re - z.re), sq_abs (w.re - z.re)]
    nlinarith [sq_nonneg ((w.re - c) - (z.re - w.re))]
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k one_pos hf.diffContOnCl hC
  simp only [one_pow, div_one] at h
  rwa [mul_assoc]


/-- An entire function which commutes with conjugation is real on the real line. -/
theorem im_ofReal_eq_zero {f : ℂ → ℂ} (real : ∀ z, f (star z) = star (f z)) (t : ℝ) : (f t).im = 0 := by
  have h := real t
  rw [show star (t : ℂ) = t from Complex.conj_ofReal t] at h
  have := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im] at this
  linarith

/-- An entire function along the real line is smooth. -/
theorem contDiff_ofReal_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) {n : ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => f t) :=
  (hf.contDiff (n := n)).restrict_scalars ℝ |>.comp Complex.ofRealCLM.contDiff

/-- A holomorphic test along the real line is smooth. -/
theorem ordinaryTest_contDiffAt_reference {n : ℕ} {b : Space n} {N : ℕ} (T : OrdinaryTest n b N)
    (line : ∀ t : ℝ, (t : ℂ) ∈ T.domain) (j : Fin n) (t : ℝ) {m : ℕ∞} :
    ContDiffAt ℝ m (fun s : ℝ => (T.real_reference s j : ℂ)) t := by
  have read : (fun s : ℝ => (T.real_reference s j : ℂ)) = fun s : ℝ => T.value s j :=
    funext fun s => (congrFun (T.real_agreement s (line s)) j).symm
  rw [read]
  have analytic : AnalyticAt ℂ (fun z => T.value z j) t :=
    (analyticAt_pi_iff.mp (T.holomorphic t (line t))) j
  exact (analytic.contDiffAt.restrict_scalars ℝ).comp t Complex.ofRealCLM.contDiff.contDiffAt

/-- The real jets of a corrected reference are the sums of the real jets. -/
theorem ordinaryTest_realJet_correct {n : ℕ} {b : Space n} {N : ℕ} (T : OrdinaryTest n b N)
    (line : ∀ t : ℝ, (t : ℂ) ∈ T.domain) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (real : ∀ z, f (star z) = star (f z)) (j : Fin n) (k : ℕ) (t : ℝ) :
    realJet k (fun s : ℝ => ((T.real_reference s j + (f s).re : ℝ) : ℂ)) t =
      realJet k (fun s : ℝ => (T.real_reference s j : ℂ)) t + realJet k (fun s : ℝ => f s) t := by
  have e : (fun s : ℝ => ((T.real_reference s j + (f s).re : ℝ) : ℂ)) =
      fun s : ℝ => (T.real_reference s j : ℂ) + f s := by
    funext s
    rw [Complex.ofReal_add]
    congr 1
    apply Complex.ext <;> simp [im_ofReal_eq_zero real s]
  unfold realJet
  rw [e, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate, ← iteratedDeriv_eq_iterate]
  exact iteratedDeriv_fun_add (ordinaryTest_contDiffAt_reference T line j t) (contDiff_ofReal_of_differentiable hf).contDiffAt

/-- A holomorphic test with an entire correction which is real on the real line and vanishes with its jets far
along it. -/
def correctedTest {n : ℕ} {b : Space n} {N : ℕ} (T : OrdinaryTest n b N) (f : ℂ → ComplexSpace n)
    (entire : ∀ j, Differentiable ℂ fun z => f z j) (real : ∀ z j, f (star z) j = star (f z j))
    (vanish : Tendsto (fun t : ℝ => f t) atTop (𝓝 0))
    (slow : ∀ j k, 0 < k → k ≤ N → Tendsto (realJet k (fun t : ℝ => f t j)) atTop (𝓝 0))
    (line : ∀ t : ℝ, (t : ℂ) ∈ T.domain) : OrdinaryTest n b N where
  domain := T.domain
  domain_open := T.domain_open
  value z := T.value z + f z
  holomorphic z hz := (T.holomorphic z hz).add (analyticAt_pi_iff.mpr fun j => (entire j).analyticAt z)
  real_symmetric z h h' := by
    funext j
    simp only [Pi.add_apply, T.real_symmetric z h h', real z j, star_add]
  start := T.start
  halfWidth := T.halfWidth
  halfWidth_positive := T.halfWidth_positive
  forward_domain := T.forward_domain
  real_reference t j := T.real_reference t j + (f t j).re
  real_agreement u hu := by
    funext j
    have h := congrFun (T.real_agreement u hu) j
    simp only [Pi.add_apply, h, Complex.ofReal_add]
    congr 1
    apply Complex.ext <;> simp [im_ofReal_eq_zero (f := fun z => f z j) (fun z => real z j) u]
  return_to_germ := by simpa using T.return_to_germ.add vanish
  slow_jets j k positive low := by
    have e := funext fun t => ordinaryTest_realJet_correct T line (f := fun z => f z j) (entire j) (fun z => real z j) j k t
    rw [e]
    simpa using (T.slow_jets j k positive low).add (slow j k positive low)

/-- Entire corrections of a family, real on the real line, with Gaussian decay about centres on the strip of
width two. -/
structure StripCorrections (r : ℕ) (κ : Type) where
  value : κ → ℂ → ComplexSpace r
  entire : ∀ a j, Differentiable ℂ fun z => value a z j
  real : ∀ a z j, value a (star z) j = star (value a z j)
  centre : κ → ℝ
  size : κ → ℝ
  size_nonneg : ∀ a, 0 ≤ size a
  bound : ℝ
  size_le : ∀ a, size a ≤ bound
  decay : ∀ a j (z : ℂ), |z.im| ≤ 2 → ‖value a z j‖ ≤ size a * Real.exp (-(z.re - centre a) ^ 2 / 2)

namespace StripCorrections

variable {r : ℕ} {κ : Type} (ψ : StripCorrections r κ)

theorem bound_nonneg (a : κ) : 0 ≤ ψ.bound := (ψ.size_nonneg a).trans (ψ.size_le a)

/-- The derivatives of a correction on the unit strip. -/
theorem iteratedDeriv_le (a : κ) (j : Fin r) (k : ℕ) {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖iteratedDeriv k (fun w => ψ.value a w j) z‖ ≤
      k.factorial * ψ.size a * Real.exp (1 / 2 - (z.re - ψ.centre a) ^ 2 / 4) :=
  norm_iteratedDeriv_le_gauss (ψ.entire a j) (ψ.size_nonneg a) (fun w hw => ψ.decay a j w hw) k hz

/-- The real jets of a correction. -/
theorem realJet_le (a : κ) (j : Fin r) (k : ℕ) (t : ℝ) :
    ‖realJet k (fun s : ℝ => ψ.value a s j) t‖ ≤
      k.factorial * ψ.size a * Real.exp (1 / 2 - (t - ψ.centre a) ^ 2 / 4) := by
  rw [realJet_ofReal_of_differentiable (ψ.entire a j)]
  simpa using ψ.iteratedDeriv_le a j k (z := (t : ℂ)) (by simp)

theorem exp_half_le {x : ℝ} : Real.exp (1 / 2 - x ^ 2 / 4) ≤ 3 := by
  have : Real.exp (1 / 2 - x ^ 2 / 4) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  linarith [Real.exp_one_lt_three]

/-- A correction vanishes far along the real line, with its jets. -/
theorem tendsto_value (a : κ) : Tendsto (fun t : ℝ => ψ.value a t) atTop (𝓝 0) := by
  have g : Tendsto (fun t : ℝ => ψ.size a * Real.exp (-(t - ψ.centre a) ^ 2 / 2)) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => -(t - ψ.centre a) ^ 2 / 2) atTop atBot := by
      have sq : Tendsto (fun t : ℝ => (t - ψ.centre a) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
      exact (tendsto_neg_atTop_atBot.comp sq).atBot_div_const (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul (ψ.size a)
  refine squeeze_zero_norm (fun t => ?_) g
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (ψ.size_nonneg a) (Real.exp_pos _).le)).mpr fun j => ?_
  simpa using ψ.decay a j t (by simp)

theorem tendsto_realJet (a : κ) (j : Fin r) (k : ℕ) :
    Tendsto (realJet k (fun t : ℝ => ψ.value a t j)) atTop (𝓝 0) := by
  have g : Tendsto (fun t : ℝ => k.factorial * ψ.size a * Real.exp (1 / 2 - (t - ψ.centre a) ^ 2 / 4)) atTop
      (𝓝 0) := by
    have : Tendsto (fun t : ℝ => 1 / 2 - (t - ψ.centre a) ^ 2 / 4) atTop atBot := by
      have sq : Tendsto (fun t : ℝ => (t - ψ.centre a) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right _ _ tendsto_id)
      exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp (sq.atTop_div_const (by norm_num)))
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul (k.factorial * ψ.size a)
  exact squeeze_zero_norm (fun t => ψ.realJet_le a j k t) g

end StripCorrections

#print axioms correctedTest
#print axioms StripCorrections.tendsto_realJet


namespace StripCorrections

variable {r : ℕ} {κ : Type} (ψ : StripCorrections r κ)

/-- A correction is bounded by its size on the strip of width two. -/
theorem norm_value_le (a : κ) {z : ℂ} (hz : |z.im| ≤ 2) : ‖ψ.value a z‖ ≤ ψ.size a := by
  refine (pi_norm_le_iff_of_nonneg (ψ.size_nonneg a)).mpr fun j => (ψ.decay a j z hz).trans ?_
  refine mul_le_of_le_one_right (ψ.size_nonneg a) (Real.exp_le_one_iff.mpr ?_)
  have := sq_nonneg (z.re - ψ.centre a)
  linarith

/-- The derivative of a correction on the unit strip. -/
theorem norm_deriv_le (a : κ) {z : ℂ} (hz : |z.im| ≤ 1) : ‖deriv (ψ.value a) z‖ ≤ 3 * ψ.size a := by
  have each (j : Fin r) : DifferentiableAt ℂ (fun w => ψ.value a w j) z := (ψ.entire a j) z
  rw [deriv_pi each]
  refine (pi_norm_le_iff_of_nonneg (by linarith [ψ.size_nonneg a])).mpr fun j => ?_
  have h := ψ.iteratedDeriv_le a j 1 hz
  rw [iteratedDeriv_one] at h
  refine h.trans ?_
  simp only [Nat.factorial_one, Nat.cast_one, one_mul]
  nlinarith [exp_half_le (x := z.re - ψ.centre a), ψ.size_nonneg a]

end StripCorrections

variable {r : ℕ} {c : Space r} {κ : Type}

private theorem real_mem_test_domain (O : StripTests r c κ) (N : ℕ) (a : κ) (t : ℝ) :
    (t : ℂ) ∈ (O.test N a).domain := by
  rw [O.test_domain]
  change |(t : ℂ).im| < O.width
  simpa using O.width_positive

/-- Strip tests of width at most one with entire corrections. Source: `04-calculus.tex:695–786`. -/
def correctedStrips (O : StripTests r c κ) (ψ : StripCorrections r κ) (narrow : O.width ≤ 1) :
    StripTests r c κ where
  width := O.width
  width_positive := O.width_positive
  value a z := O.value a z + ψ.value a z
  reference a t j := O.reference a t j + (ψ.value a t j).re
  start := O.start
  test N a := correctedTest (O.test N a) (ψ.value a) (ψ.entire a) (ψ.real a) (ψ.tendsto_value a)
    (fun j k _ _ => ψ.tendsto_realJet a j k) (real_mem_test_domain O N a)
  test_value N a := by
    funext z
    change (O.test N a).value z + ψ.value a z = O.value a z + ψ.value a z
    rw [O.test_value]
  test_reference N a := by
    funext t j
    change (O.test N a).real_reference t j + (ψ.value a t j).re = O.reference a t j + (ψ.value a t j).re
    rw [O.test_reference]
  test_start N a := O.test_start N a
  test_domain N a := O.test_domain N a
  test_width N a := O.test_width N a
  bound := O.bound + 3 * (|ψ.bound| + 1)
  bound_positive := by have := O.bound_positive; positivity
  value_bound a z hz := by
    have im : |z.im| ≤ 2 := by have : |z.im| < O.width := hz; linarith
    calc ‖O.value a z + ψ.value a z‖ ≤ ‖O.value a z‖ + ‖ψ.value a z‖ := norm_add_le _ _
      _ ≤ O.bound + ψ.size a := add_le_add (O.value_bound a z hz) (ψ.norm_value_le a im)
      _ ≤ O.bound + 3 * (|ψ.bound| + 1) := by
          have := (ψ.size_le a).trans (le_abs_self ψ.bound)
          linarith [abs_nonneg ψ.bound]
  slope_bound a z hz := by
    have im : |z.im| ≤ 1 := by have : |z.im| < O.width := hz; linarith
    have hO : DifferentiableAt ℂ (O.value a) z := by
      have h := (O.test 0 a).holomorphic z (by rw [O.test_domain]; exact hz)
      rw [O.test_value] at h
      exact h.differentiableAt
    have hψ : DifferentiableAt ℂ (ψ.value a) z := differentiableAt_pi.mpr fun j => (ψ.entire a j) z
    change ‖deriv (fun w => O.value a w + ψ.value a w) z‖ ≤ _
    have m : HasDerivAt (fun w => O.value a w + ψ.value a w) (deriv (O.value a) z + deriv (ψ.value a) z) z :=
      hO.hasDerivAt.add hψ.hasDerivAt
    rw [m.deriv]
    calc ‖deriv (O.value a) z + deriv (ψ.value a) z‖ ≤ ‖deriv (O.value a) z‖ + ‖deriv (ψ.value a) z‖ :=
          norm_add_le _ _
      _ ≤ O.bound + 3 * ψ.size a := add_le_add (O.slope_bound a z hz) (ψ.norm_deriv_le a im)
      _ ≤ O.bound + 3 * (|ψ.bound| + 1) := by
          have := (ψ.size_le a).trans (le_abs_self ψ.bound)
          linarith [abs_nonneg ψ.bound]
  jetBound k := O.jetBound k + k.factorial * 3 * (|ψ.bound| + 1)
  jet_bound a j k u := by
    have e := ordinaryTest_realJet_correct (O.test 0 a) (real_mem_test_domain O 0 a) (f := fun z => ψ.value a z j)
      (ψ.entire a j) (fun z => ψ.real a z j) j k u
    rw [O.test_reference] at e
    change ‖realJet k (fun v => ((O.reference a v j + (ψ.value a v j).re : ℝ) : ℂ)) u‖ ≤ _
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add (O.jet_bound a j k u) ((ψ.realJet_le a j k u).trans ?_))
    have s := (ψ.size_le a).trans (le_abs_self ψ.bound)
    have f0 : (0 : ℝ) ≤ k.factorial := Nat.cast_nonneg _
    have E := StripCorrections.exp_half_le (x := u - ψ.centre a)
    have E0 := Real.exp_pos (1 / 2 - (u - ψ.centre a) ^ 2 / 4)
    have s0 := ψ.size_nonneg a
    calc (k.factorial : ℝ) * ψ.size a * Real.exp (1 / 2 - (u - ψ.centre a) ^ 2 / 4) ≤
          k.factorial * (|ψ.bound| + 1) * 3 := by gcongr; linarith
      _ = k.factorial * 3 * (|ψ.bound| + 1) := by ring

/-- The values of the corrected tests. -/
theorem correctedStrips_value (O : StripTests r c κ) (ψ : StripCorrections r κ) (narrow : O.width ≤ 1) (a : κ)
    (z : ℂ) : (correctedStrips O ψ narrow).value a z = O.value a z + ψ.value a z := rfl

/-- The real jets of the corrected tests are those of the tests plus those of the corrections. -/
theorem correctedStrips_realJet (O : StripTests r c κ) (ψ : StripCorrections r κ) (narrow : O.width ≤ 1) (a : κ)
    (j : Fin r) (k : ℕ) (u : ℝ) :
    realJet k (fun v => ((correctedStrips O ψ narrow).reference a v j : ℂ)) u =
      realJet k (fun v => (O.reference a v j : ℂ)) u + realJet k (fun v : ℝ => ψ.value a v j) u := by
  have e := ordinaryTest_realJet_correct (O.test 0 a) (real_mem_test_domain O 0 a) (f := fun z => ψ.value a z j)
    (ψ.entire a j) (fun z => ψ.real a z j) j k u
  rw [O.test_reference] at e
  exact e


/-- Corrections which are small on the windows about the anchors keep slow strip tests slow. Far from its centre a
correction is flat; near it the centre is close to the anchor. Source: `04-calculus.tex:46–57,751–786`. -/
theorem slowAbout_correctedStrips {O : StripTests r c κ} {ψ : StripCorrections r κ} (narrow : O.width ≤ 1)
    {anchor : κ → ℝ} (slow : O.SlowAbout anchor O.start)
    (small : ∀ L : ℝ, ∃ modulus : VanishingModulus, ∀ a, |ψ.centre a - anchor a| ≤ L →
      ψ.size a ≤ modulus.value (ψ.centre a)) :
    (correctedStrips O ψ narrow).SlowAbout anchor (correctedStrips O ψ narrow).start := by
  intro L k positive
  obtain ⟨m₁, h₁⟩ := slow L k positive
  classical
  set B := |ψ.bound| + 1 with hB
  have B0 : 0 < B := by positivity
  have f0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  let F : κ × Fin r → ℝ → ℝ := fun p u => if O.start p.1 ≤ u ∧ |u - anchor p.1| ≤ L then
      k.factorial * ψ.size p.1 * Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) else 0
  have sizeB (a : κ) : ψ.size a ≤ B := (ψ.size_le a).trans ((le_abs_self _).trans (by linarith))
  obtain ⟨m₂, h₂⟩ := exists_familyModulus F
    (fun p u => by
      simp only [F]
      split_ifs
      · exact mul_nonneg (mul_nonneg f0.le (ψ.size_nonneg _)) (Real.exp_pos _).le
      · exact le_rfl)
    (k.factorial * B * 3)
    (fun p u => by
      simp only [F]
      split_ifs
      · have := StripCorrections.exp_half_le (x := u - ψ.centre p.1)
        have := sizeB p.1
        have := ψ.size_nonneg p.1
        have := Real.exp_pos (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4)
        calc (k.factorial : ℝ) * ψ.size p.1 * Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) ≤
              k.factorial * B * 3 := by gcongr
          _ = k.factorial * B * 3 := rfl
      · positivity)
    (fun ε tolerance => by
      -- far from the centre the Gaussian is small
      have tail : Tendsto (fun D : ℝ => Real.exp (1 / 2 - D ^ 2 / 4)) atTop (𝓝 0) := by
        have : Tendsto (fun D : ℝ => 1 / 2 - D ^ 2 / 4) atTop atBot :=
          tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
            ((tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)))
        exact Real.tendsto_exp_atBot.comp this
      obtain ⟨D₀, gauss⟩ := eventually_atTop.mp (tail.eventually
        (eventually_le_nhds (show (0 : ℝ) < ε / (k.factorial * B) by positivity)))
      set D := max D₀ 0
      obtain ⟨modulus, window⟩ := small (L + D)
      obtain ⟨V, late⟩ := eventually_atTop.mp (modulus.tends_zero.eventually
        (eventually_le_nhds (show (0 : ℝ) < ε / (3 * k.factorial) by positivity)))
      refine ⟨V + D, fun p u after => ?_⟩
      simp only [F]
      split_ifs with inside
      · obtain ⟨-, close⟩ := inside
        have E := StripCorrections.exp_half_le (x := u - ψ.centre p.1)
        have E0 := Real.exp_pos (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4)
        have s0 := ψ.size_nonneg p.1
        by_cases far : D ≤ |u - ψ.centre p.1|
        · have sq : D ^ 2 ≤ (u - ψ.centre p.1) ^ 2 := by
            have D0 : 0 ≤ D := le_max_right _ _
            nlinarith [sq_abs (u - ψ.centre p.1), abs_nonneg (u - ψ.centre p.1)]
          have g : Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) ≤ ε / (k.factorial * B) :=
            (Real.exp_le_exp.mpr (by linarith)).trans (gauss D (le_max_left _ _))
          calc (k.factorial : ℝ) * ψ.size p.1 * Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) ≤
                k.factorial * B * (ε / (k.factorial * B)) := by gcongr; exact sizeB p.1
            _ = ε := by field_simp
        · have near : |ψ.centre p.1 - anchor p.1| ≤ L + D := by
            have := abs_sub_le (ψ.centre p.1) u (anchor p.1)
            rw [abs_sub_comm] at far
            linarith [not_le.mp far]
          have centred : V ≤ ψ.centre p.1 := by
            have := le_abs_self (u - ψ.centre p.1)
            linarith [not_le.mp far]
          have s := (window p.1 near).trans (late _ centred)
          calc (k.factorial : ℝ) * ψ.size p.1 * Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) ≤
                k.factorial * (ε / (3 * k.factorial)) * 3 := by gcongr
            _ = ε := by field_simp
      · exact tolerance.le)
  refine ⟨⟨fun u => m₁.value u + m₂.value u, fun u => add_nonneg (m₁.nonnegative u) (m₂.nonnegative u),
    by simpa using m₁.tends_zero.add m₂.tends_zero⟩, fun a j u start close => ?_⟩
  rw [correctedStrips_realJet]
  refine (norm_add_le _ _).trans (add_le_add (h₁ a j u start close) ?_)
  have h := h₂ (a, j) u
  simp only [F, if_pos (show O.start a ≤ u ∧ |u - anchor a| ≤ L from ⟨start, close⟩)] at h
  exact (ψ.realJet_le a j k u).trans h


private theorem abs_le_abs_of_uIcc_zero {t v : ℝ} (ht : t ∈ uIcc 0 v) : |t| ≤ |v| := by
  rcases Set.mem_uIcc.mp ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans h1)]; exact h1
  · rw [abs_of_nonpos h1, abs_of_nonpos (h0.trans h1)]; linarith

/-- The vertical jets of a strip test near the real line follow the real Taylor polynomial of its reference, by the
estimates of Cauchy on the strip, with any bound of the values on the strip. Source: `04-calculus.tex:46–57,745–786`. -/
theorem stripTests_verticalTaylor (O : StripTests r c κ) (a : κ) (j : Fin r) (J : ℕ) (u : ℝ) {v : ℝ}
    (near : |v| ≤ O.width / 4) {B : ℝ} (bounded : ∀ z ∈ interpolationStrip O.width, ‖O.value a z‖ ≤ B) (p : ℕ)
    (hp : p ≤ J) :
    ‖realJet p (fun w : ℝ => O.value a ((u : ℂ) + Complex.I * w) j) v -
      realJet p (realTaylor J (fun t => (O.reference a t j : ℂ)) u) v‖ ≤
        (J + 1).factorial * B / (O.width / 2) ^ (J + 1) * |v| ^ (J + 1 - p) := by
  have w0 := O.width_positive
  set U := interpolationStrip O.width
  have openU : IsOpen U := by
    change IsOpen {z : ℂ | |z.im| < O.width}
    exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have analytic : AnalyticOnNhd ℂ (O.value a) U := by
    have h := (O.test 0 a).holomorphic
    rwa [O.test_value, O.test_domain] at h
  have hg : DifferentiableOn ℂ (fun z => O.value a z j) U := fun z hz =>
    ((analyticAt_pi_iff.mp (analytic z hz)) j).differentiableAt.differentiableWithinAt
  have href : (fun t : ℝ => (O.reference a t j : ℂ)) =ᶠ[𝓝 u] fun t : ℝ => O.value a t j := by
    refine Filter.Eventually.of_forall fun t => ?_
    have h := congrFun ((O.test 0 a).real_agreement t (real_mem_test_domain O 0 a t)) j
    rw [O.test_value, O.test_reference] at h
    exact h.symm
  have segment : ∀ t ∈ uIcc 0 v, (u : ℂ) + Complex.I * t ∈ U := by
    intro t ht
    change |((u : ℂ) + Complex.I * t).im| < O.width
    have : |t| ≤ |v| := abs_le_abs_of_uIcc_zero ht
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]
    linarith
  have curvature : ∀ t ∈ uIcc 0 v, ‖iteratedDeriv (J + 1) (fun z => O.value a z j) ((u : ℂ) + Complex.I * t)‖ ≤
      (J + 1).factorial * B / (O.width / 2) ^ (J + 1) := by
    intro t ht
    set z := (u : ℂ) + Complex.I * t
    have zim : |z.im| ≤ O.width / 4 := by
      have : |t| ≤ |v| := abs_le_abs_of_uIcc_zero ht
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      linarith
    have ball_in : closedBall z (O.width / 2) ⊆ U := by
      intro w hw
      change |w.im| < O.width
      have d := Complex.abs_im_le_norm (w - z)
      rw [Complex.sub_im] at d
      have := mem_closedBall_iff_norm.mp hw
      have := abs_sub_abs_le_abs_sub w.im z.im
      linarith
    have cl : DiffContOnCl ℂ (fun z => O.value a z j) (ball z (O.width / 2)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball z (by positivity)]
      exact hg.mono ball_in
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (J + 1) (by positivity) cl fun w hw => ?_
    have inside : w ∈ U := ball_in (sphere_subset_closedBall hw)
    exact (norm_le_pi_norm (O.value a w) j).trans (bounded w inside)
  exact holomorphic_taylor_comparison openU hg href J segment curvature p hp

/-- Corrections at most one vanishing modulus at their centres keep strip tests slow after their starts. Far from its
centre a correction is flat; near it the centre is late. Source: `04-calculus.tex:46–57,660–664,751–786`. -/
theorem slowAfter_correctedStrips {O : StripTests r c κ} {ψ : StripCorrections r κ}
    (narrow : O.width ≤ 1) {start : κ → ℝ} (slow : O.SlowAfter start)
    (small : ∃ modulus : VanishingModulus, ∀ a, ψ.size a ≤ modulus.value (ψ.centre a)) :
    (correctedStrips O ψ narrow).SlowAfter start := by
  intro k positive
  obtain ⟨m₁, h₁⟩ := slow k positive
  obtain ⟨modulus, window⟩ := small
  set B := |ψ.bound| + 1 with hB
  have B0 : 0 < B := by positivity
  have f0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  let F : κ × Fin r → ℝ → ℝ := fun p u => k.factorial * ψ.size p.1 * Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4)
  have sizeB (a : κ) : ψ.size a ≤ B := (ψ.size_le a).trans ((le_abs_self _).trans (by linarith))
  obtain ⟨m₂, h₂⟩ := exists_familyModulus F
    (fun p u => mul_nonneg (mul_nonneg f0.le (ψ.size_nonneg _)) (Real.exp_pos _).le)
    (k.factorial * B * 3)
    (fun p u => by
      have := StripCorrections.exp_half_le (x := u - ψ.centre p.1)
      have := sizeB p.1
      have := ψ.size_nonneg p.1
      have := Real.exp_pos (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4)
      change (k.factorial : ℝ) * ψ.size p.1 * Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) ≤ k.factorial * B * 3
      gcongr)
    (fun ε tolerance => by
      -- far from the centre the Gaussian is small; near it the centre is late
      have tail : Tendsto (fun D : ℝ => Real.exp (1 / 2 - D ^ 2 / 4)) atTop (𝓝 0) := by
        have : Tendsto (fun D : ℝ => 1 / 2 - D ^ 2 / 4) atTop atBot :=
          tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
            ((tendsto_pow_atTop (by norm_num)).atTop_div_const (by norm_num)))
        exact Real.tendsto_exp_atBot.comp this
      obtain ⟨D₀, gauss⟩ := eventually_atTop.mp (tail.eventually
        (eventually_le_nhds (show (0 : ℝ) < ε / (k.factorial * B) by positivity)))
      set D := max D₀ 0
      obtain ⟨V, late⟩ := eventually_atTop.mp (modulus.tends_zero.eventually
        (eventually_le_nhds (show (0 : ℝ) < ε / (3 * k.factorial) by positivity)))
      refine ⟨V + D, fun p u after => ?_⟩
      change (k.factorial : ℝ) * ψ.size p.1 * Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) ≤ ε
      have E := StripCorrections.exp_half_le (x := u - ψ.centre p.1)
      have E0 := Real.exp_pos (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4)
      have s0 := ψ.size_nonneg p.1
      by_cases far : D ≤ |u - ψ.centre p.1|
      · have sq : D ^ 2 ≤ (u - ψ.centre p.1) ^ 2 := by
          have D0 : 0 ≤ D := le_max_right _ _
          nlinarith [sq_abs (u - ψ.centre p.1), abs_nonneg (u - ψ.centre p.1)]
        have g : Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) ≤ ε / (k.factorial * B) :=
          (Real.exp_le_exp.mpr (by linarith)).trans (gauss D (le_max_left _ _))
        calc (k.factorial : ℝ) * ψ.size p.1 * Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) ≤
              k.factorial * B * (ε / (k.factorial * B)) := by gcongr; exact sizeB p.1
          _ = ε := by field_simp
      · have centred : V ≤ ψ.centre p.1 := by
          have := le_abs_self (u - ψ.centre p.1)
          linarith [not_le.mp far]
        have s := (window p.1).trans (late _ centred)
        calc (k.factorial : ℝ) * ψ.size p.1 * Real.exp (1 / 2 - (u - ψ.centre p.1) ^ 2 / 4) ≤
              k.factorial * (ε / (3 * k.factorial)) * 3 := by gcongr
          _ = ε := by field_simp)
  refine ⟨⟨fun u => m₁.value u + m₂.value u, fun u => add_nonneg (m₁.nonnegative u) (m₂.nonnegative u),
    by simpa using m₁.tends_zero.add m₂.tends_zero⟩, fun a j u past => ?_⟩
  rw [correctedStrips_realJet]
  exact (norm_add_le _ _).trans (add_le_add (h₁ a j u past) ((ψ.realJet_le a j k u).trans (h₂ (a, j) u)))

#print axioms realJet_ofReal_of_differentiable
#print axioms norm_iteratedDeriv_le_gauss
#print axioms correctedStrips
#print axioms correctedStrips_realJet
#print axioms slowAbout_correctedStrips
#print axioms slowAfter_correctedStrips
#print axioms stripTests_verticalTaylor

end Hilbert16.CleanRoom
