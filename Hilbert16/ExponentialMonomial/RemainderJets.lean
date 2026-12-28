import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Raw
import Hilbert16.ExponentialMonomial.Shift
import Hilbert16.PacketCalculus.AmbientJetProducts
import Hilbert16.PacketCalculus.AmbientRateTranslation
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.ExponentialTranslation
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OwningScaleFunctions
import Hilbert16.Retest.JetProduct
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

/-- The strictly later monomial is smooth on the retained room. -/
theorem laterMonomial_smooth {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (γ : Space m) (j : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (R.laterMonomialValue j γ) R.domain := by
  unfold CurrentRoom.laterMonomialValue
  apply ContDiffOn.cexp
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i _
  exact contDiffOn_const.mul (R.scale_smooth i.val)

/-- The later-room correction exponent is smooth on the common room. -/
theorem laterDifference_smooth {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y => R.laterMonomialDifferenceExponent S j γ y)
      (R.domain ∩ S.domain) := by
  unfold CurrentRoom.laterMonomialDifferenceExponent
  apply ContDiffOn.neg
  apply ContDiffOn.sum
  intro i _
  apply ContDiffOn.mul contDiffOn_const
  apply ContDiffOn.sub
  · exact (R.scale_smooth i.val).mono fun y hy => hy.1
  · exact (S.scale_smooth i.val).mono fun y hy => hy.2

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

/-- The factored Taylor defect is smooth on the common room. -/
theorem tailMonomial_remainder_smooth {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun y =>
      Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
        S.laterMonomialValue j γ y *
          (Complex.exp (R.laterMonomialDifferenceExponent S j γ y) -
            exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)))
      (R.domain ∩ S.domain) := by
  apply ContDiffOn.mul
  · apply ContDiffOn.mul
    · exact (scaledExponential_smooth R (-(γ j : ℂ)) j).mono fun y hy => hy.1
    · exact (laterMonomial_smooth S γ j).mono fun y hy => hy.2
  · apply ContDiffOn.sub
    · exact (laterDifference_smooth R S γ j).cexp
    · exact exponentialTaylor_smooth (laterDifference_smooth R S γ j) N

/-- Moving the later monomial retains every independent derivative word.
Source: 04-calculus.tex:337–350. -/
theorem tailMonomial_translate_jets {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (word : List (ComplexDerivativeSlot (n + k)))
    (x : ComplexSpace (n + k)) :
    complexIndependentJet word (fun y => R.monomialValue (tailExponent γ j) y) x =
      complexIndependentJet word (fun y =>
        Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
          (S.laterMonomialValue j γ y *
            Complex.exp (R.laterMonomialDifferenceExponent S j γ y))) x := by
  have hf : (fun y => R.monomialValue (tailExponent γ j) y) =
      fun y => Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
        (S.laterMonomialValue j γ y *
          Complex.exp (R.laterMonomialDifferenceExponent S j γ y)) :=
    funext fun y => tailMonomial_translate R S γ j y
  rw [hf]

/-- The scalar Taylor defect factors before any derivative is taken.
Source: 04-calculus.tex:337–350. -/
theorem tailMonomial_remainder_factor {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ) (x : ComplexSpace (n + k)) :
    R.monomialValue (tailExponent γ j) x -
        Complex.exp (-(γ j : ℂ) * R.scaleValue j x) *
          S.laterMonomialValue j γ x *
            exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ x) =
      Complex.exp (-(γ j : ℂ) * R.scaleValue j x) *
        S.laterMonomialValue j γ x *
          (Complex.exp (R.laterMonomialDifferenceExponent S j γ x) -
            exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ x)) := by
  set a := Complex.exp (-(γ j : ℂ) * R.scaleValue j x)
  set b := S.laterMonomialValue j γ x
  set d := R.laterMonomialDifferenceExponent S j γ x
  have htrans : R.monomialValue (tailExponent γ j) x = a * (b * Complex.exp d) := by
    simpa [a, b, d] using tailMonomial_translate R S γ j x
  rw [htrans]
  ring

/-- Every independent jet of the Taylor defect is the jet of its factored form.
Source: 04-calculus.tex:337–350. -/
theorem tailMonomial_remainder_jets {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ)
    (word : List (ComplexDerivativeSlot (n + k))) (x : ComplexSpace (n + k)) :
    complexIndependentJet word (fun y =>
        R.monomialValue (tailExponent γ j) y -
          Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
            S.laterMonomialValue j γ y *
              exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)) x =
      complexIndependentJet word (fun y =>
        Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
          S.laterMonomialValue j γ y *
            (Complex.exp (R.laterMonomialDifferenceExponent S j γ y) -
              exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y))) x := by
  have hf : (fun y =>
      R.monomialValue (tailExponent γ j) y -
        Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
          S.laterMonomialValue j γ y *
            exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)) =
      fun y => Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
        S.laterMonomialValue j γ y *
          (Complex.exp (R.laterMonomialDifferenceExponent S j γ y) -
            exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)) :=
    funext fun y => tailMonomial_remainder_factor R S γ j N y
  rw [hf]

/-- The empty derivative word is the scalar Taylor remainder.
Source: 04-calculus.tex:337–350. -/
theorem tailMonomial_taylor_remainder_emptyJet {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ) (x : ComplexSpace (n + k)) :
    ‖complexIndependentJet [] (fun y =>
        R.monomialValue (tailExponent γ j) y -
          Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
            S.laterMonomialValue j γ y *
              exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)) x‖ ≤
      ‖Complex.exp (-(γ j : ℂ) * R.scaleValue j x)‖ *
        ‖S.laterMonomialValue j γ x‖ *
          ‖R.laterMonomialDifferenceExponent S j γ x‖ ^ N *
            Real.exp ‖R.laterMonomialDifferenceExponent S j γ x‖ := by
  simpa [complexIndependentJet] using tailMonomial_taylor_remainder R S γ j N x

/-- The first independent derivative of an exponential multiplies by the
exponential itself. Source: 04-calculus.tex:337–350. -/
theorem independentJet_exp_slot {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (slot : ComplexDerivativeSlot d) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot] (fun y => Complex.exp (f y)) x =
      Complex.exp (f x) * complexIndependentJet [slot] f x := by
  rcases slot with ⟨j, imaginary⟩
  have hdiff : DifferentiableAt ℝ f x :=
    (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hexp := hdiff.hasFDerivAt.cexp
  change fderiv ℝ (fun y => Complex.exp (f y)) x
      (Pi.single j (if imaginary then Complex.I else 1)) =
    Complex.exp (f x) *
      fderiv ℝ f x (Pi.single j (if imaginary then Complex.I else 1))
  rw [hexp.fderiv]
  simp only [smul_apply, smul_eq_mul]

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

/-- One derivative of the Taylor defect is at most the previous scalar remainder
times the derivative of the exponent. Source: 04-calculus.tex:344–350. -/
theorem independentJet_exp_sub_taylor_slot_bound {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (slot : ComplexDerivativeSlot d) {x : ComplexSpace d} (hx : x ∈ U) (N : ℕ) :
    ‖complexIndependentJet [slot]
        (fun y => Complex.exp (f y) - exponentialTaylor N (f y)) x‖ ≤
      ‖f x‖ ^ (N - 1) * Real.exp ‖f x‖ * ‖complexIndependentJet [slot] f x‖ := by
  rw [independentJet_exp_sub_taylor_slot hU hf slot hx N, norm_mul]
  exact mul_le_mul_of_nonneg_right (exponentialTaylor_remainder (N - 1) (f x))
    (norm_nonneg _)

/-- The later-room correction has that differentiated Taylor defect. -/
theorem laterDifference_remainder_slot {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ) (slot : ComplexDerivativeSlot (n + k))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    complexIndependentJet [slot] (fun y =>
        Complex.exp (R.laterMonomialDifferenceExponent S j γ y) -
          exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)) x =
      (Complex.exp (R.laterMonomialDifferenceExponent S j γ x) -
          exponentialTaylor (N - 1) (R.laterMonomialDifferenceExponent S j γ x)) *
        complexIndependentJet [slot]
          (fun y => R.laterMonomialDifferenceExponent S j γ y) x :=
  independentJet_exp_sub_taylor_slot (R.domain_open.inter S.domain_open)
    (laterDifference_smooth R S γ j) slot hx N

/-- The later-room Taylor defect obeys the same one-derivative bound. -/
theorem laterDifference_remainder_slot_bound {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ) (slot : ComplexDerivativeSlot (n + k))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    ‖complexIndependentJet [slot] (fun y =>
        Complex.exp (R.laterMonomialDifferenceExponent S j γ y) -
          exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)) x‖ ≤
      ‖R.laterMonomialDifferenceExponent S j γ x‖ ^ (N - 1) *
        Real.exp ‖R.laterMonomialDifferenceExponent S j γ x‖ *
          ‖complexIndependentJet [slot]
            (fun y => R.laterMonomialDifferenceExponent S j γ y) x‖ :=
  independentJet_exp_sub_taylor_slot_bound (R.domain_open.inter S.domain_open)
    (laterDifference_smooth R S γ j) slot hx N

/-- The later-room exponential correction obeys the same first-derivative rule. -/
theorem laterDifference_exp_slot {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (slot : ComplexDerivativeSlot (n + k))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    complexIndependentJet [slot]
        (fun y => Complex.exp (R.laterMonomialDifferenceExponent S j γ y)) x =
      Complex.exp (R.laterMonomialDifferenceExponent S j γ x) *
        complexIndependentJet [slot]
          (fun y => R.laterMonomialDifferenceExponent S j γ y) x :=
  independentJet_exp_slot (R.domain_open.inter S.domain_open)
    (laterDifference_smooth R S γ j) slot hx

/-- A scaled current factor obeys the same first-derivative rule. -/
theorem scaledExponential_slot {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (c : ℂ) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    complexIndependentJet [slot] (fun y => Complex.exp (c * R.scaleValue j y)) x =
      Complex.exp (c * R.scaleValue j x) *
        complexIndependentJet [slot] (fun y => c * R.scaleValue j y) x :=
  independentJet_exp_slot R.domain_open (contDiffOn_const.mul (R.scale_smooth j)) slot hx

/-- The first independent derivative of a product is the two-term Leibniz rule. -/
theorem independentJet_mul_slot {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (slot : ComplexDerivativeSlot d) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot] (fun y => f y * g y) x =
      complexIndependentJet [slot] f x * g x + f x * complexIndependentJet [slot] g x := by
  rw [independentJet_mul hU hf hg [slot] hx]
  simp [derivativePartitions, complexIndependentJet, add_zero]

/-- The first independent derivative of a triple product splits across the
three factors. -/
theorem independentJet_mul_slot_three {d : ℕ} {f g h : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
    (slot : ComplexDerivativeSlot d) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot] (fun y => f y * g y * h y) x =
      complexIndependentJet [slot] f x * g x * h x +
        f x * complexIndependentJet [slot] g x * h x +
        f x * g x * complexIndependentJet [slot] h x := by
  have hfg : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => f y * g y) U := hf.mul hg
  rw [independentJet_mul_slot hU hfg hh slot hx,
    independentJet_mul_slot hU hf hg slot hx]
  ring

/-- One independent derivative of the translated Taylor defect is the Leibniz
expansion of its three smooth factors. Source: 04-calculus.tex:337–350. -/
theorem tailMonomial_remainder_slot {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ) (slot : ComplexDerivativeSlot (n + k))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    complexIndependentJet [slot] (fun y =>
        R.monomialValue (tailExponent γ j) y -
          Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
            S.laterMonomialValue j γ y *
              exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)) x =
      complexIndependentJet [slot]
          (fun y => Complex.exp (-(γ j : ℂ) * R.scaleValue j y)) x *
        S.laterMonomialValue j γ x *
          (Complex.exp (R.laterMonomialDifferenceExponent S j γ x) -
            exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ x)) +
        Complex.exp (-(γ j : ℂ) * R.scaleValue j x) *
          complexIndependentJet [slot] (S.laterMonomialValue j γ) x *
            (Complex.exp (R.laterMonomialDifferenceExponent S j γ x) -
              exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ x)) +
        Complex.exp (-(γ j : ℂ) * R.scaleValue j x) *
          S.laterMonomialValue j γ x *
            ((Complex.exp (R.laterMonomialDifferenceExponent S j γ x) -
                exponentialTaylor (N - 1) (R.laterMonomialDifferenceExponent S j γ x)) *
              complexIndependentJet [slot]
                (fun y => R.laterMonomialDifferenceExponent S j γ y) x) := by
  let U : Set (ComplexSpace (n + k)) := R.domain ∩ S.domain
  have hU : IsOpen U := R.domain_open.inter S.domain_open
  let a : ComplexSpace (n + k) → ℂ :=
    fun y => Complex.exp (-(γ j : ℂ) * R.scaleValue j y)
  let b : ComplexSpace (n + k) → ℂ := S.laterMonomialValue j γ
  let d : ComplexSpace (n + k) → ℂ :=
    fun y => R.laterMonomialDifferenceExponent S j γ y
  let r : ComplexSpace (n + k) → ℂ :=
    fun y => Complex.exp (d y) - exponentialTaylor N (d y)
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) a U :=
    (scaledExponential_smooth R (-(γ j : ℂ)) j).mono fun y hy => hy.1
  have hb : ContDiffOn ℝ (⊤ : ℕ∞) b U :=
    (laterMonomial_smooth S γ j).mono fun y hy => hy.2
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) d U := laterDifference_smooth R S γ j
  have hr : ContDiffOn ℝ (⊤ : ℕ∞) r U := hd.cexp.sub (exponentialTaylor_smooth hd N)
  rw [tailMonomial_remainder_jets]
  have hsplit := independentJet_mul_slot_three hU ha hb hr slot hx
  simp only [a, b, r, d] at hsplit
  rw [hsplit]
  have hdefect := independentJet_exp_sub_taylor_slot hU hd slot hx N
  simp only [d] at hdefect
  rw [hdefect]

/-- The one-derivative Leibniz expansion is bounded by the scalar Taylor
defect and the previous truncation. Source: 04-calculus.tex:344–350. -/
theorem tailMonomial_remainder_slot_bound {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ) (slot : ComplexDerivativeSlot (n + k))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    ‖complexIndependentJet [slot] (fun y =>
        R.monomialValue (tailExponent γ j) y -
          Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
            S.laterMonomialValue j γ y *
              exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)) x‖ ≤
      ‖complexIndependentJet [slot]
          (fun y => Complex.exp (-(γ j : ℂ) * R.scaleValue j y)) x‖ *
        ‖S.laterMonomialValue j γ x‖ *
          (‖R.laterMonomialDifferenceExponent S j γ x‖ ^ N *
            Real.exp ‖R.laterMonomialDifferenceExponent S j γ x‖) +
        ‖Complex.exp (-(γ j : ℂ) * R.scaleValue j x)‖ *
          ‖complexIndependentJet [slot] (S.laterMonomialValue j γ) x‖ *
            (‖R.laterMonomialDifferenceExponent S j γ x‖ ^ N *
              Real.exp ‖R.laterMonomialDifferenceExponent S j γ x‖) +
        ‖Complex.exp (-(γ j : ℂ) * R.scaleValue j x)‖ *
          ‖S.laterMonomialValue j γ x‖ *
            (‖R.laterMonomialDifferenceExponent S j γ x‖ ^ (N - 1) *
              Real.exp ‖R.laterMonomialDifferenceExponent S j γ x‖ *
                ‖complexIndependentJet [slot]
                  (fun y => R.laterMonomialDifferenceExponent S j γ y) x‖) := by
  rw [tailMonomial_remainder_slot R S γ j N slot hx]
  set dx := R.laterMonomialDifferenceExponent S j γ x
  set a' := complexIndependentJet [slot]
    (fun y => Complex.exp (-(γ j : ℂ) * R.scaleValue j y)) x
  set b0 := S.laterMonomialValue j γ x
  set rN := Complex.exp dx - exponentialTaylor N dx
  set a0 := Complex.exp (-(γ j : ℂ) * R.scaleValue j x)
  set b' := complexIndependentJet [slot] (S.laterMonomialValue j γ) x
  set d' := complexIndependentJet [slot]
    (fun y => R.laterMonomialDifferenceExponent S j γ y) x
  set rPrev := Complex.exp dx - exponentialTaylor (N - 1) dx
  have h1 : ‖a' * b0 * rN‖ ≤ ‖a'‖ * ‖b0‖ * (‖dx‖ ^ N * Real.exp ‖dx‖) := by
    rw [norm_mul, norm_mul]
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (exponentialTaylor_remainder N dx) (norm_nonneg b0))
        (norm_nonneg a')
  have h2 : ‖a0 * b' * rN‖ ≤ ‖a0‖ * ‖b'‖ * (‖dx‖ ^ N * Real.exp ‖dx‖) := by
    rw [norm_mul, norm_mul]
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (exponentialTaylor_remainder N dx) (norm_nonneg b'))
        (norm_nonneg a0)
  have h3 : ‖a0 * b0 * (rPrev * d')‖ ≤
      ‖a0‖ * ‖b0‖ * (‖dx‖ ^ (N - 1) * Real.exp ‖dx‖ * ‖d'‖) := by
    have hr : ‖rPrev * d'‖ ≤ (‖dx‖ ^ (N - 1) * Real.exp ‖dx‖) * ‖d'‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (exponentialTaylor_remainder (N - 1) dx)
        (norm_nonneg d')
    rw [norm_mul, norm_mul]
    simpa [mul_assoc] using
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hr (norm_nonneg b0))
        (norm_nonneg a0)
  calc
    ‖a' * b0 * rN + a0 * b' * rN + a0 * b0 * (rPrev * d')‖ ≤
        ‖a' * b0 * rN + a0 * b' * rN‖ + ‖a0 * b0 * (rPrev * d')‖ :=
      norm_add_le _ _
    _ ≤ ‖a' * b0 * rN‖ + ‖a0 * b' * rN‖ + ‖a0 * b0 * (rPrev * d')‖ :=
      add_le_add (norm_add_le (a' * b0 * rN) (a0 * b' * rN)) le_rfl
    _ ≤ ‖a'‖ * ‖b0‖ * (‖dx‖ ^ N * Real.exp ‖dx‖) +
          ‖a0‖ * ‖b'‖ * (‖dx‖ ^ N * Real.exp ‖dx‖) +
          ‖a0‖ * ‖b0‖ * (‖dx‖ ^ (N - 1) * Real.exp ‖dx‖ * ‖d'‖) :=
      add_le_add (add_le_add h1 h2) h3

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

/-- Negation passes through every independent derivative word. -/
theorem independentJet_neg {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (_hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word (fun y => -f y) x =
      -complexIndependentJet word f x := by
  induction word generalizing x with
  | nil => rfl
  | cons slot word ih =>
    rcases slot with ⟨j, imaginary⟩
    have he : complexIndependentJet word (fun y => -f y) =ᶠ[𝓝 x]
        (fun y => -complexIndependentJet word f y) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    change fderiv ℝ (complexIndependentJet word (fun y => -f y)) x
        (Pi.single j (if imaginary then Complex.I else 1)) =
      -fderiv ℝ (complexIndependentJet word f) x
        (Pi.single j (if imaginary then Complex.I else 1))
    rw [he.fderiv_eq, fderiv_fun_neg]
    simp only [neg_apply]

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

/-- Every derivative of the later-monomial exponent is the same linear
combination of scale derivatives. Source: 04-calculus.tex:337–350. -/
theorem laterMonomial_exponent_jets {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (γ : Space m) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    complexIndependentJet word
        (fun y => -∑ i : LaterRate j, (γ i.val : ℂ) * R.scaleValue i.val y) x =
      -∑ i : LaterRate j, (γ i.val : ℂ) *
        complexIndependentJet word (R.scaleValue i.val) x := by
  have hterm : ∀ i : LaterRate j, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (γ i.val : ℂ) * R.scaleValue i.val y) R.domain :=
    fun i => contDiffOn_const.mul (R.scale_smooth i.val)
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ i : LaterRate j, (γ i.val : ℂ) * R.scaleValue i.val y) R.domain :=
    ContDiffOn.sum fun i _ => hterm i
  rw [independentJet_neg R.domain_open hsum word hx]
  congr 1
  rw [independentJet_finset_sum R.domain_open (fun i _ => hterm i) word hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact independentJet_const_mul R.domain_open (R.scale_smooth i.val)
    (γ i.val : ℂ) word hx

/-- The later-monomial exponent is bounded by the weighted scale jets.
Source: 04-calculus.tex:344–350. -/
theorem laterMonomial_exponent_norm {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (γ : Space m) (j : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    ‖complexIndependentJet word
        (fun y => -∑ i : LaterRate j, (γ i.val : ℂ) * R.scaleValue i.val y) x‖ ≤
      ∑ i : LaterRate j, ‖(γ i.val : ℂ)‖ *
        ‖complexIndependentJet word (R.scaleValue i.val) x‖ := by
  rw [laterMonomial_exponent_jets R γ j word hx, norm_neg]
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  exact le_of_eq (norm_mul _ _)

/-- One independent derivative of a later monomial multiplies by the
derivative of its scale exponent. Source: 04-calculus.tex:337–350. -/
theorem laterMonomial_slot {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (γ : Space m) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    complexIndependentJet [slot] (R.laterMonomialValue j γ) x =
      R.laterMonomialValue j γ x *
        complexIndependentJet [slot]
          (fun y => -∑ i : LaterRate j, (γ i.val : ℂ) * R.scaleValue i.val y) x := by
  have hexp : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => -∑ i : LaterRate j, (γ i.val : ℂ) * R.scaleValue i.val y) R.domain := by
    apply ContDiffOn.neg
    refine ContDiffOn.sum fun i _ => ?_
    exact contDiffOn_const.mul (R.scale_smooth i.val)
  unfold CurrentRoom.laterMonomialValue
  exact independentJet_exp_slot R.domain_open hexp slot hx

/-- That later-monomial derivative is at most the monomial times the
weighted scale jets. Source: 04-calculus.tex:344–350. -/
theorem laterMonomial_slot_bound {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (γ : Space m) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    ‖complexIndependentJet [slot] (R.laterMonomialValue j γ) x‖ ≤
      ‖R.laterMonomialValue j γ x‖ *
        ∑ i : LaterRate j, ‖(γ i.val : ℂ)‖ *
          ‖complexIndependentJet [slot] (R.scaleValue i.val) x‖ := by
  rw [laterMonomial_slot R γ j slot hx, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (laterMonomial_exponent_norm R γ j [slot] hx) (norm_nonneg _)

/-- Every derivative of a later-room rate difference is the same linear
combination of scale differences. Source: 04-calculus.tex:315–336. -/
theorem laterDifference_exponent_jets {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (word : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    complexIndependentJet word
        (fun y => R.laterMonomialDifferenceExponent S j γ y) x =
      -∑ i : LaterRate j, (γ i.val : ℂ) *
        (complexIndependentJet word (R.scaleValue i.val) x -
          complexIndependentJet word (S.scaleValue i.val) x) := by
  unfold CurrentRoom.laterMonomialDifferenceExponent
  have hterm : ∀ i : LaterRate j, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (γ i.val : ℂ) * (R.scaleValue i.val y - S.scaleValue i.val y))
      (R.domain ∩ S.domain) := by
    intro i
    apply ContDiffOn.mul contDiffOn_const
    apply ContDiffOn.sub
    · exact (R.scale_smooth i.val).mono fun y hy => hy.1
    · exact (S.scale_smooth i.val).mono fun y hy => hy.2
  have hsum : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => ∑ i : LaterRate j,
        (γ i.val : ℂ) * (R.scaleValue i.val y - S.scaleValue i.val y))
      (R.domain ∩ S.domain) :=
    ContDiffOn.sum fun i _ => hterm i
  rw [independentJet_neg (R.domain_open.inter S.domain_open) hsum word hx]
  congr 1
  rw [independentJet_finset_sum (R.domain_open.inter S.domain_open)
    (fun i _ => hterm i) word hx]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => R.scaleValue i.val y - S.scaleValue i.val y)
      (R.domain ∩ S.domain) :=
    ((R.scale_smooth i.val).mono fun y hy => hy.1).sub
      ((S.scale_smooth i.val).mono fun y hy => hy.2)
  rw [independentJet_const_mul (R.domain_open.inter S.domain_open) hsub
      (γ i.val : ℂ) word hx,
    independentJet_sub (R.domain_open.inter S.domain_open)
      ((R.scale_smooth i.val).mono fun y hy => hy.1)
      ((S.scale_smooth i.val).mono fun y hy => hy.2) word hx]

/-- The rate-difference derivative is bounded by the weighted scale jets.
Source: 04-calculus.tex:344–350. -/
theorem laterDifference_exponent_norm {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (word : List (ComplexDerivativeSlot (n + k)))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    ‖complexIndependentJet word
        (fun y => R.laterMonomialDifferenceExponent S j γ y) x‖ ≤
      ∑ i : LaterRate j, ‖(γ i.val : ℂ)‖ *
        (‖complexIndependentJet word (R.scaleValue i.val) x‖ +
          ‖complexIndependentJet word (S.scaleValue i.val) x‖) := by
  rw [laterDifference_exponent_jets R S γ j word hx, norm_neg]
  refine le_trans (norm_sum_le _ _) ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)

/-- The scaled current factor's first derivative carries the constant weight
in front of the scale derivative. Source: 04-calculus.tex:337–350. -/
theorem scaledExponential_slot_expand {sign : Bool} {band : Fin m}
    (R : CurrentRoom C sign band) (c : ℂ) (j : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) {x : ComplexSpace (n + k)}
    (hx : x ∈ R.domain) :
    complexIndependentJet [slot] (fun y => Complex.exp (c * R.scaleValue j y)) x =
      Complex.exp (c * R.scaleValue j x) *
        (c * complexIndependentJet [slot] (R.scaleValue j) x) := by
  rw [scaledExponential_slot R c j slot hx,
    independentJet_const_mul R.domain_open (R.scale_smooth j) c [slot] hx]

/-- One derivative of the translated Taylor defect is controlled by jets of
the retained scales. Source: 04-calculus.tex:337–350. -/
theorem tailMonomial_remainder_slot_scale_bound {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (γ : Space m) (j : Fin m) (N : ℕ) (slot : ComplexDerivativeSlot (n + k))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    ‖complexIndependentJet [slot] (fun y =>
        R.monomialValue (tailExponent γ j) y -
          Complex.exp (-(γ j : ℂ) * R.scaleValue j y) *
            S.laterMonomialValue j γ y *
              exponentialTaylor N (R.laterMonomialDifferenceExponent S j γ y)) x‖ ≤
      (‖Complex.exp (-(γ j : ℂ) * R.scaleValue j x)‖ *
          (‖(-(γ j : ℂ))‖ * ‖complexIndependentJet [slot] (R.scaleValue j) x‖)) *
        ‖S.laterMonomialValue j γ x‖ *
          (‖R.laterMonomialDifferenceExponent S j γ x‖ ^ N *
            Real.exp ‖R.laterMonomialDifferenceExponent S j γ x‖) +
        (‖Complex.exp (-(γ j : ℂ) * R.scaleValue j x)‖ *
            (‖S.laterMonomialValue j γ x‖ *
              ∑ i : LaterRate j, ‖(γ i.val : ℂ)‖ *
                ‖complexIndependentJet [slot] (S.scaleValue i.val) x‖)) *
          (‖R.laterMonomialDifferenceExponent S j γ x‖ ^ N *
            Real.exp ‖R.laterMonomialDifferenceExponent S j γ x‖) +
        ‖Complex.exp (-(γ j : ℂ) * R.scaleValue j x)‖ *
          ‖S.laterMonomialValue j γ x‖ *
            (‖R.laterMonomialDifferenceExponent S j γ x‖ ^ (N - 1) *
              Real.exp ‖R.laterMonomialDifferenceExponent S j γ x‖ *
              ∑ i : LaterRate j, ‖(γ i.val : ℂ)‖ *
                (‖complexIndependentJet [slot] (R.scaleValue i.val) x‖ +
                  ‖complexIndependentJet [slot] (S.scaleValue i.val) x‖)) := by
  refine le_trans (tailMonomial_remainder_slot_bound R S γ j N slot hx) ?_
  set c : ℂ := -(γ j : ℂ)
  set a' := complexIndependentJet [slot]
    (fun y => Complex.exp (c * R.scaleValue j y)) x
  set b0 := S.laterMonomialValue j γ x
  set dx := R.laterMonomialDifferenceExponent S j γ x
  set remN := ‖dx‖ ^ N * Real.exp ‖dx‖
  set a0 := Complex.exp (c * R.scaleValue j x)
  set b' := complexIndependentJet [slot] (S.laterMonomialValue j γ) x
  set d' := complexIndependentJet [slot]
    (fun y => R.laterMonomialDifferenceExponent S j γ y) x
  set remPrev := ‖dx‖ ^ (N - 1) * Real.exp ‖dx‖
  set scaleR := complexIndependentJet [slot] (R.scaleValue j) x
  set laterSum := ∑ i : LaterRate j, ‖(γ i.val : ℂ)‖ *
    ‖complexIndependentJet [slot] (S.scaleValue i.val) x‖
  set diffSum := ∑ i : LaterRate j, ‖(γ i.val : ℂ)‖ *
    (‖complexIndependentJet [slot] (R.scaleValue i.val) x‖ +
      ‖complexIndependentJet [slot] (S.scaleValue i.val) x‖)
  have ha : ‖a'‖ = ‖a0‖ * (‖c‖ * ‖scaleR‖) := by
    unfold a' a0 scaleR
    rw [scaledExponential_slot_expand R c j slot hx.1, norm_mul, norm_mul]
  have hb : ‖b'‖ ≤ ‖b0‖ * laterSum := by
    unfold b' b0 laterSum
    exact laterMonomial_slot_bound S γ j slot hx.2
  have hd : ‖d'‖ ≤ diffSum := by
    unfold d' diffSum
    exact laterDifference_exponent_norm R S γ j [slot] hx
  have hremN : 0 ≤ remN :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _)
  have hremPrev : 0 ≤ remPrev :=
    mul_nonneg (pow_nonneg (norm_nonneg _) _) (Real.exp_nonneg _)
  have h1 : ‖a'‖ * ‖b0‖ * remN ≤
      (‖a0‖ * (‖c‖ * ‖scaleR‖)) * ‖b0‖ * remN := by
    rw [ha]
  have h2 : ‖a0‖ * ‖b'‖ * remN ≤ (‖a0‖ * (‖b0‖ * laterSum)) * remN :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _)) hremN
  have h3 : ‖a0‖ * ‖b0‖ * (remPrev * ‖d'‖) ≤
      ‖a0‖ * ‖b0‖ * (remPrev * diffSum) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd hremPrev)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact add_le_add (add_le_add h1 h2) h3

/-- One independent derivative of a retained scale multiplies by that scale.
Source: 04-calculus.tex:141–158. -/
theorem scale_slot {sign : Bool} {band : Fin m} (R : CurrentRoom C sign band)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain) :
    complexIndependentJet [slot] (R.scaleValue i) x =
      R.scaleValue i x *
        complexIndependentJet [slot]
          (fun y => (C.logarithm sign band i).value (R.logarithm i) y) x := by
  have hlog : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (C.logarithm sign band i).value (R.logarithm i) y) R.domain :=
    ((C.logarithm sign band i).smooth (R.logarithm i)).mono
      (fun y hy => ((R.mem_domain y).mp hy).1 i)
  unfold CurrentRoom.scaleValue
  exact independentJet_exp_slot R.domain_open hlog slot hx

/-- The norm of that scale derivative splits into the scale and the
logarithm derivative. -/
theorem scale_slot_norm {sign : Bool} {band : Fin m} (R : CurrentRoom C sign band)
    (i : Fin m) (slot : ComplexDerivativeSlot (n + k))
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain) :
    ‖complexIndependentJet [slot] (R.scaleValue i) x‖ =
      ‖R.scaleValue i x‖ *
        ‖complexIndependentJet [slot]
          (fun y => (C.logarithm sign band i).value (R.logarithm i) y) x‖ := by
  rw [scale_slot R i slot hx, norm_mul]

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

/-- At a last node the translation exponent is only the background difference.
Source: 04-calculus.tex:317–324. -/
theorem translationExponent_maximal {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (i : Fin m) (hmax : ∀ l : Fin m, ¬ i < l) (x : ComplexSpace (n + k)) :
    ‖R.translationExponent S i x‖ ≤
      ‖(C.background sign band i).value (R.background i) x -
        (C.background sign' band' i).value (S.background i) x‖ := by
  refine le_trans (translationExponent_norm R S i x) ?_
  have hempty : Finset.univ.filter (fun l : Fin m => i < l) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro l _
    exact hmax l
  simp [hempty, Finset.sum_empty, zero_add]

/-- The map `t ↦ t exp t` is increasing on the nonnegative reals. -/
theorem mul_exp_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.exp a ≤ b * Real.exp b := by
  have hexp : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
  exact mul_le_mul hab hexp (Real.exp_nonneg a) (ha.trans hab)

/-- A last dependent scale differs from the outer scale by at most the outer
scale times the order-one defect of the background difference.
Source: 04-calculus.tex:317–329. -/
theorem rate_difference_maximal {sign sign' : Bool} {band band' : Fin m}
    (R : CurrentRoom C sign band) (S : CurrentRoom C sign' band')
    (i : Fin m) (hi : i ∉ Set.range F.freeNode) (hmax : ∀ l : Fin m, ¬ i < l)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain ∩ S.domain) :
    ‖R.scaleValue i x - S.scaleValue i x‖ ≤
      ‖S.scaleValue i x‖ *
        (‖(C.background sign band i).value (R.background i) x -
            (C.background sign' band' i).value (S.background i) x‖ *
          Real.exp ‖(C.background sign band i).value (R.background i) x -
            (C.background sign' band' i).value (S.background i) x‖) := by
  refine le_trans (rate_difference_norm R S i hi hx) ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact mul_exp_mono (norm_nonneg _) (translationExponent_maximal R S i hmax x)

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
