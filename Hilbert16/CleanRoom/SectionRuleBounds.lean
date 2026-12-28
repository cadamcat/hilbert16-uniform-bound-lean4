import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.SectionVisible
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # The jets of the visible rule are bounded

The rule `1/2 + arctan (Re x₀) / π` depends on the real part of one coordinate. Every jet of a
word is a multiple, by zero or one, of the derivative of its order of the profile at that real
part. The derivatives of the profile of positive order are real parts of
`r! (-i)^r (1 + i t)^{-(r+1)} / π`, and `|1 + i t| ≥ 1`, so the jet of a word of length `r` is
at most `r! + 1` everywhere.
Source: `04-calculus.tex:95–122,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint

section RuleBounds

/-- The profile of the rule. -/
def ruleProfile (t : ℝ) : ℝ := 1 / 2 + Real.arctan t / Real.pi

theorem contDiff_ruleProfile {N : WithTop ℕ∞} : ContDiff ℝ N ruleProfile :=
  contDiff_const.add (Real.contDiff_arctan.div_const _)

/-- The complex derivatives behind the profile. -/
def ruleTerm (r : ℕ) (w : ℂ) : ℂ :=
  ((Real.pi : ℂ)⁻¹ * (r.factorial : ℂ) * (-Complex.I) ^ r) * ((1 + Complex.I * w)⁻¹) ^ (r + 1)

theorem ruleTerm_hasDerivAt (r : ℕ) {w : ℂ} (hw : 1 + Complex.I * w ≠ 0) :
    HasDerivAt (ruleTerm r) (ruleTerm (r + 1) w) w := by
  have h1 : HasDerivAt (fun v : ℂ => 1 + Complex.I * v) Complex.I w := by
    simpa using ((hasDerivAt_id w).const_mul Complex.I).const_add 1
  have h2 := (h1.fun_inv hw).fun_pow (r + 1)
  have h3 := h2.const_mul ((Real.pi : ℂ)⁻¹ * (r.factorial : ℂ) * (-Complex.I) ^ r)
  have key : ruleTerm (r + 1) w = ((Real.pi : ℂ)⁻¹ * (r.factorial : ℂ) * (-Complex.I) ^ r) *
      (((r + 1 : ℕ) : ℂ) * ((1 + Complex.I * w)⁻¹) ^ (r + 1 - 1) * (-Complex.I / (1 + Complex.I * w) ^ 2)) := by
    simp only [ruleTerm, Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel, div_eq_mul_inv]
    generalize (1 + Complex.I * w) = a
    rw [← inv_pow]
    ring
  rw [key]
  exact h3

theorem one_add_I_mul_ne (t : ℝ) : 1 + Complex.I * (t : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

theorem one_le_norm_one_add_I_mul (t : ℝ) : 1 ≤ ‖1 + Complex.I * (t : ℂ)‖ := by
  have h := Complex.abs_re_le_norm (1 + Complex.I * (t : ℂ))
  simpa using h

/-- The real parts of the complex derivatives. -/
def rulePart (r : ℕ) (t : ℝ) : ℝ := (ruleTerm r t).re

theorem rulePart_hasDerivAt (r : ℕ) (t : ℝ) : HasDerivAt (rulePart r) (rulePart (r + 1) t) t :=
  (ruleTerm_hasDerivAt r (one_add_I_mul_ne t)).real_of_complex

theorem deriv_rulePart (r : ℕ) : deriv (rulePart r) = rulePart (r + 1) :=
  funext fun t => (rulePart_hasDerivAt r t).deriv

theorem rulePart_zero (t : ℝ) : rulePart 0 t = 1 / (1 + t ^ 2) / Real.pi := by
  simp only [rulePart, ruleTerm, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, zero_add, pow_one]
  rw [show ((Real.pi : ℂ))⁻¹ = ((Real.pi⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
    Complex.inv_re, Complex.normSq_apply]
  simp
  field_simp

theorem deriv_ruleProfile : deriv ruleProfile = rulePart 0 := by
  funext t
  rw [rulePart_zero]
  have h := ((Real.hasDerivAt_arctan t).div_const Real.pi).const_add (1 / 2)
  exact h.deriv

theorem iteratedDeriv_ruleProfile (r : ℕ) : iteratedDeriv (r + 1) ruleProfile = rulePart r := by
  induction r with
  | zero => rw [iteratedDeriv_one, deriv_ruleProfile]
  | succ r ih => rw [iteratedDeriv_succ, ih, deriv_rulePart]

theorem abs_rulePart_le (r : ℕ) (t : ℝ) : |rulePart r t| ≤ r.factorial := by
  refine (Complex.abs_re_le_norm _).trans ?_
  have hpi : (Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hinv : ‖(1 + Complex.I * (t : ℂ))⁻¹‖ ≤ 1 := by
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (one_le_norm_one_add_I_mul t)
  simp only [ruleTerm, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_natCast]
  rw [norm_inv] at hinv
  calc Real.pi⁻¹ * (r.factorial : ℝ) * ‖1 + Complex.I * (t : ℂ)‖⁻¹ ^ (r + 1)
      ≤ 1 * (r.factorial : ℝ) * 1 := by
        gcongr
        exact pow_le_one₀ (by positivity) hinv
    _ = r.factorial := by ring

theorem abs_ruleProfile_le (t : ℝ) : |ruleProfile t| ≤ 1 := by
  have lower := Real.neg_pi_div_two_lt_arctan t
  have upper := Real.arctan_lt_pi_div_two t
  have pi := Real.pi_pos
  have below : -(1 / 2 : ℝ) < Real.arctan t / Real.pi := by
    rw [lt_div_iff₀ pi]
    linarith
  have above : Real.arctan t / Real.pi < 1 / 2 := by
    rw [div_lt_iff₀ pi]
    linarith
  rw [abs_le]
  constructor <;> simp only [ruleProfile] <;> linarith

/-- Every derivative of the profile is at most its order's factorial plus one. -/
theorem abs_iteratedDeriv_ruleProfile_le (r : ℕ) (t : ℝ) :
    |iteratedDeriv r ruleProfile t| ≤ r.factorial + 1 := by
  cases r with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (abs_ruleProfile_le t).trans (by simp)
  | succ r =>
    rw [iteratedDeriv_ruleProfile]
    have := abs_rulePart_le r t
    have hf : (r.factorial : ℝ) ≤ (r + 1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ r)
    linarith

theorem visibleRule_eq {N : ℕ} (h : 0 < N) :
    visibleRule N = fun x : ComplexSpace N => ((ruleProfile (x ⟨0, h⟩).re : ℝ) : ℂ) :=
  funext (visibleRule_of_pos h)

/-- Every jet of the rule is a multiple, by zero or one, of the profile's derivative of its order at
the real part of the first coordinate. -/
theorem visibleRule_jet {N : ℕ} (h : 0 < N) (word : List (ComplexDerivativeSlot N)) :
    ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ ∀ x, complexIndependentJet word (visibleRule N) x =
      ((c * iteratedDeriv word.length ruleProfile (x ⟨0, h⟩).re : ℝ) : ℂ) := by
  induction word with
  | nil =>
    refine ⟨1, Or.inr rfl, fun x => ?_⟩
    simp [complexIndependentJet, visibleRule_eq h]
  | cons slot rest ih =>
    obtain ⟨c, hc, hjet⟩ := ih
    obtain ⟨j, imaginary⟩ := slot
    let v : ComplexSpace N := Pi.single j (if imaginary then Complex.I else 1)
    refine ⟨c * (v ⟨0, h⟩).re, ?_, fun x => ?_⟩
    · by_cases hj : j = ⟨0, h⟩
      · subst hj
        cases imaginary <;> simp [v] <;> tauto
      · left
        simp [v, Pi.single_apply, Ne.symm hj]
    · have same : complexIndependentJet rest (visibleRule N) = fun y : ComplexSpace N =>
          Complex.ofReal (c * iteratedDeriv rest.length ruleProfile (y ⟨0, h⟩).re) := funext hjet
      change fderiv ℝ (complexIndependentJet rest (visibleRule N)) x v = _
      let L : ComplexSpace N →L[ℝ] ℝ := Complex.reCLM.comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) ⟨0, h⟩).restrictScalars ℝ)
      have inner : HasFDerivAt (fun y : ComplexSpace N => (y ⟨0, h⟩).re) L x := L.hasFDerivAt
      have diff : Differentiable ℝ (iteratedDeriv rest.length ruleProfile) :=
        ContDiff.differentiable_iteratedDeriv' rest.length contDiff_ruleProfile
      have outer : HasDerivAt (fun s : ℝ => c * iteratedDeriv rest.length ruleProfile s)
          (c * iteratedDeriv (rest.length + 1) ruleProfile (x ⟨0, h⟩).re) (x ⟨0, h⟩).re := by
        rw [iteratedDeriv_succ]
        exact (diff _).hasDerivAt.const_mul c
      have real := outer.comp_hasFDerivAt x inner
      have complex : HasFDerivAt (fun y : ComplexSpace N =>
          ((c * iteratedDeriv rest.length ruleProfile (y ⟨0, h⟩).re : ℝ) : ℂ)) _ x :=
        Complex.ofRealCLM.hasFDerivAt.comp x real
      rw [same, complex.fderiv]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.smul_apply,
        Complex.ofRealCLM_apply, smul_eq_mul, List.length_cons]
      congr 1
      simp only [L, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.proj_apply, Complex.reCLM_apply]
      ring

/-- Every jet of the rule of a word of length `r` is at most `r! + 1`. -/
theorem norm_visibleRule_jet_le (N : ℕ) (word : List (ComplexDerivativeSlot N)) (x : ComplexSpace N) :
    ‖complexIndependentJet word (visibleRule N) x‖ ≤ word.length.factorial + 1 := by
  by_cases h : 0 < N
  · obtain ⟨c, hc, hjet⟩ := visibleRule_jet h word
    rw [hjet, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hc' : |c| ≤ 1 := by rcases hc with rfl | rfl <;> simp
    calc |c| * |iteratedDeriv word.length ruleProfile (x ⟨0, h⟩).re|
        ≤ 1 * (word.length.factorial + 1) :=
          mul_le_mul hc' (abs_iteratedDeriv_ruleProfile_le _ _) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  · cases word with
    | nil =>
      simp only [complexIndependentJet, visibleRule, h, dite_false, List.length_nil,
        Nat.factorial_zero, Nat.cast_one]
      rw [Complex.norm_real, Real.norm_eq_abs]
      norm_num
    | cons slot _ => exact absurd (Nat.lt_of_le_of_lt (Nat.zero_le _) slot.1.isLt) h

/-- The logarithmic size of every jet of the rule along a finite set of words is at most one
constant. -/
theorem visibleRule_logPlusNorm_le (N : ℕ) (words : Finset (List (ComplexDerivativeSlot N))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ word ∈ words, ∀ x, logPlusNorm (complexIndependentJet word (visibleRule N) x) ≤ K := by
  let S := words.sup List.length
  have one : (1 : ℝ) ≤ S.factorial := by exact_mod_cast Nat.factorial_pos S
  refine ⟨Real.log ((S.factorial : ℝ) + 1), Real.log_nonneg (by linarith), fun word hw x => ?_⟩
  have hlen : word.length ≤ S := Finset.le_sup (f := List.length) hw
  have hfac : (word.length.factorial : ℝ) ≤ S.factorial := by exact_mod_cast Nat.factorial_le hlen
  have hbound : ‖complexIndependentJet word (visibleRule N) x‖ ≤ (S.factorial : ℝ) + 1 :=
    (norm_visibleRule_jet_le N word x).trans (by linarith)
  unfold logPlusNorm
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (max_le (by linarith) hbound)

#print axioms abs_iteratedDeriv_ruleProfile_le
#print axioms visibleRule_jet
#print axioms norm_visibleRule_jet_le
#print axioms visibleRule_logPlusNorm_le

end RuleBounds

end Hilbert16.CleanRoom
