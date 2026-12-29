import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.AmbientJetProducts
/-!
# Independent jets of a translated tail monomial

The later-room translation is an identity of ambient functions, so every
independent derivative word agrees before a path is substituted. The scalar
Taylor defect factors through the current scale and the later monomial, and
the first derivative of an exponential is multiplication by that exponential.
Source: 04-calculus.tex:337–350.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set Filter
open scoped BigOperators Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A constant multiple of one retained scale stays smooth. -/
theorem scaledExponential_smooth {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (c : ℂ) (j : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => Complex.exp (c * R.scaleValue j y)) R.domain :=
  (contDiffOn_const.mul (R.scale_smooth j)).cexp

/-- The scalar Taylor polynomial of a smooth exponent is smooth. -/
theorem exponentialTaylor_smooth {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (N : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => exponentialTaylor N (f y)) U := by
  unfold exponentialTaylor
  refine ContDiffOn.sum fun p _ => ?_
  exact (hf.pow p).div_const (p.factorial : ℂ)

/-- Differentiating a truncated exponential series lowers the truncation by one. -/
theorem exponentialTaylor_coeff_deriv (N : ℕ) (z : ℂ) :
    ∑ p ∈ Finset.range N, (p : ℂ) * z ^ (p - 1) / (p.factorial : ℂ) =
      exponentialTaylor (N - 1) z := by
  induction N with
  | zero => simp [exponentialTaylor]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    by_cases hN : N = 0
    · subst N
      simp [exponentialTaylor, Nat.factorial, pow_zero]
    · have hpos : 0 < N := Nat.pos_of_ne_zero hN
      rw [ih]
      have hindex : N + 1 - 1 = N := Nat.add_sub_cancel N 1
      rw [hindex]
      have hcancel : N - 1 + 1 = N := Nat.sub_add_cancel hpos
      have htail : exponentialTaylor N z =
          exponentialTaylor (N - 1) z + z ^ (N - 1) / ((N - 1).factorial : ℂ) := by
        conv_lhs => rw [← hcancel]
        unfold exponentialTaylor
        rw [Finset.sum_range_succ]
      rw [htail]
      congr 1
      have hfact : (N.factorial : ℂ) = (N : ℂ) * ((N - 1).factorial : ℂ) := by
        have hsucc : N = (N - 1).succ := by omega
        rw [hsucc, Nat.factorial_succ, Nat.cast_mul, Nat.succ_eq_add_one, hcancel]
      rw [hfact]
      exact mul_div_mul_left (z ^ (N - 1)) ((N - 1).factorial : ℂ)
        (by exact_mod_cast hN)

/-- The scalar Taylor polynomial has derivative equal to the previous truncation. -/
theorem hasDerivAt_exponentialTaylor (N : ℕ) (z : ℂ) :
    HasDerivAt (exponentialTaylor N) (exponentialTaylor (N - 1) z) z := by
  have hterm : ∀ p ∈ Finset.range N,
      HasDerivAt (fun w : ℂ => w ^ p / (p.factorial : ℂ))
        ((p : ℂ) * z ^ (p - 1) / (p.factorial : ℂ)) z := by
    intro p _
    simpa [mul_one] using
      (HasDerivAt.pow (hasDerivAt_id' (x := z)) p).div_const (p.factorial : ℂ)
  unfold exponentialTaylor
  exact (HasDerivAt.fun_sum hterm).congr_deriv (exponentialTaylor_coeff_deriv N z)

/-- Composition with a smooth exponent keeps the same lowered truncation. -/
theorem fderiv_exponentialTaylor_comp {d : ℕ} {f : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (hf : DifferentiableAt ℝ f x) (N : ℕ) :
    fderiv ℝ (fun y => exponentialTaylor N (f y)) x =
      exponentialTaylor (N - 1) (f x) • fderiv ℝ f x :=
  ((hasDerivAt_exponentialTaylor N (f x)).comp_hasFDerivAt x hf.hasFDerivAt).fderiv

/-- One independent derivative of an exponential Taylor defect multiplies the
previous defect by the derivative of the exponent. Source: 04-calculus.tex:344–350. -/
theorem independentJet_exp_sub_taylor_slot {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (slot : ComplexDerivativeSlot d) {x : ComplexSpace d} (hx : x ∈ U) (N : ℕ) :
    complexIndependentJet [slot]
        (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x =
      (Complex.exp (f x) - exponentialTaylor (N - 1) (f x)) *
        complexIndependentJet [slot] f x := by
  rcases slot with ⟨j, imaginary⟩
  have hdiff : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hexp := hdiff.hasFDerivAt.cexp
  have htaylor := fderiv_exponentialTaylor_comp hdiff N
  have hexpFun : DifferentiableAt ℝ (fun y => Complex.exp (f y)) x := hdiff.cexp
  have htaylorFun : DifferentiableAt ℝ (fun y => exponentialTaylor N (f y)) x :=
    ((hasDerivAt_exponentialTaylor N (f x)).comp_hasFDerivAt x
      hdiff.hasFDerivAt).differentiableAt
  change fderiv ℝ (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x
      (Pi.single j (if imaginary then Complex.I else 1)) =
    (Complex.exp (f x) - exponentialTaylor (N - 1) (f x)) *
      fderiv ℝ f x (Pi.single j (if imaginary then Complex.I else 1))
  rw [fderiv_fun_sub hexpFun htaylorFun, hexp.fderiv, htaylor]
  simp only [sub_apply, smul_apply, smul_eq_mul, sub_mul]

/-- Constant multiplication passes through every independent derivative word. -/
theorem independentJet_const_mul {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (c : ℂ)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => c * f y) x =
      c * complexIndependentJet word f x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot word ih =>
    rcases slot with ⟨j, imaginary⟩
    have he : complexIndependentJet word (fun y => c * f y) =ᶠ[𝓝 x]
        (fun y => c * complexIndependentJet word f y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    have hdf := ((independentJet_smooth hU hf word).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
    change fderiv ℝ (complexIndependentJet word (fun y => c * f y)) x
        (Pi.single j (if imaginary then Complex.I else 1)) =
      c * fderiv ℝ (complexIndependentJet word f) x
        (Pi.single j (if imaginary then Complex.I else 1))
    rw [he.fderiv_eq, fderiv_const_mul hdf c]
    simp only [smul_apply, smul_eq_mul]

/-- Every independent derivative of the zero function vanishes. -/
theorem independentJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
    funext x
    change fderiv ℝ (complexIndependentJet rest (0 : ComplexSpace d → ℂ)) x _ = 0
    rw [ih]
    change fderiv ℝ (fun _ : ComplexSpace d => (0 : ℂ)) x _ = 0
    rw [fderiv_const_apply]
    rfl

/-- A finite sum of smooth functions differentiates term by term. -/
theorem independentJet_finset_sum {d : ℕ} {ι : Type*} {s : Finset ι}
    {A : ι → ComplexSpace d → ℂ} {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hA : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (A i) U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => ∑ i ∈ s, A i y) x =
      ∑ i ∈ s, complexIndependentJet word (A i) x := by
  classical
  revert hA
  induction s using Finset.induction_on with
  | empty =>
    intro _
    simp only [Finset.sum_empty]
    change complexIndependentJet word (0 : ComplexSpace d → ℂ) x = 0
    exact congrFun (independentJet_zero word) x
  | @insert a s ha ih =>
    intro hA
    have hAa : ContDiffOn ℝ (⊤ : ℕ∞) (A a) U := hA a (Finset.mem_insert_self a s)
    have hAs : ∀ i ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (A i) U :=
      fun i hi => hA i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y => ∑ i ∈ insert a s, A i y) =
        fun y => A a y + ∑ i ∈ s, A i y := by
      funext y
      rw [Finset.sum_insert ha]
    rw [hfun, Finset.sum_insert ha,
      independentJet_add hU hAa (ContDiffOn.sum hAs) word hx]
    exact congrArg (complexIndependentJet word (A a) x + ·) (ih hAs)

/-- The first Taylor polynomial of the exponential is the constant one. -/
theorem exponentialTaylor_one (z : ℂ) : exponentialTaylor 1 z = 1 := by
  simp [exponentialTaylor, Nat.factorial, pow_zero]

/-- The unit gap of an exponential is the order-one Taylor remainder.
Source: 04-calculus.tex:325–329. -/
theorem norm_exp_sub_one (z : ℂ) :
    ‖Complex.exp z - 1‖ ≤ ‖z‖ * Real.exp ‖z‖ := by
  simpa [exponentialTaylor_one z] using exponentialTaylor_remainder 1 z

/-- A dependent rate gap is at most the outer scale times the order-one
exponential defect of the translation exponent. Source: 04-calculus.tex:317–329. -/
theorem rate_difference_norm {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    ‖R.scaleValue i x - S.scaleValue i x‖ ≤
      ‖S.scaleValue i x‖ *
        (‖R.translationExponent S i x‖ *
          Real.exp ‖R.translationExponent S i x‖) := by
  rw [R.rate_difference S i hi x hx, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_exp_sub_one _) (norm_nonneg _)

/-- The translation exponent is the later scale gaps plus one background
difference. Source: 04-calculus.tex:317–324. -/
theorem translationExponent_norm {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (i : Fin m) (x : ComplexSpace (n + k)) :
    ‖R.translationExponent S i x‖ ≤
      ∑ l ∈ Finset.univ.filter (i < ·),
        ‖(F.coefficient i l : ℂ)‖ * ‖R.scaleValue l x - S.scaleValue l x‖ +
      ‖(C.background sign band i).value (R.background i) x -
        (C.background sign' band' i).value (S.background i) x‖ := by
  unfold CurrentRoom.translationExponent
  rw [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg]
  refine le_trans (norm_add_le _ _) ?_
  refine add_le_add ?_ le_rfl
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun _ _ => ?_
  exact le_of_eq (norm_mul _ _)

/-- The map `t ↦ t exp t` is increasing on the nonnegative reals. -/
theorem mul_exp_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.exp a ≤ b * Real.exp b := by
  have hexp : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  exact mul_le_mul hab hexp (Real.exp_nonneg a) (ha.trans hab)

/-- A dependent scale gap is the outer scale times the order-one defect of
the later gaps and the background difference. Source: 04-calculus.tex:317–329. -/
theorem rate_difference_step {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (i : Fin m) (hi : i ∉ Set.range F.freeNode)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    ‖R.scaleValue i x - S.scaleValue i x‖ ≤
      ‖S.scaleValue i x‖ *
        ((∑ l ∈ Finset.univ.filter (i < ·),
            ‖(F.coefficient i l : ℂ)‖ * ‖R.scaleValue l x - S.scaleValue l x‖ +
          ‖(C.background sign band i).value (R.background i) x -
            (C.background sign' band' i).value (S.background i) x‖) *
          Real.exp (∑ l ∈ Finset.univ.filter (i < ·),
            ‖(F.coefficient i l : ℂ)‖ * ‖R.scaleValue l x - S.scaleValue l x‖ +
          ‖(C.background sign band i).value (R.background i) x -
            (C.background sign' band' i).value (S.background i) x‖)) := by
  refine le_trans (rate_difference_norm R S i hi hx) ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact mul_exp_mono (norm_nonneg _) (translationExponent_norm R S i x)

end Hilbert16.ExponentialMonomial
