import Hilbert16.AdditivePrimitives.ResonanceInverse
import Hilbert16.AdditivePrimitives.TorusAveraging
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorPolynomial
import Hilbert16.Blueprint.Elimination.FormalPrimitives.RationalResonanceInverse
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowProfileEuler
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordForcing
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordPolynomials
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ZeroConstantPrimitive
import Hilbert16.Blueprint.PrimitiveModels
/-!
# Canonical formal slow primitives

The slow profiles and the logarithmic clock correction carry rational weights;
after multiplication by a common denominator `D` they become the integer
weights of a diagonal circle action on the profile slots, trivial on the
ordinary parameters. A word of rational degree `d` at slow order `j` then
asks to invert `(d - j) + E + ∂_L`, where `E` is the weighted profile Euler
operator; on a profile monomial this is the rational resonance operator. The
inverse is constructed by circle averages: the resonant frequency is projected
and integrated in the logarithm with zero constant, and the remaining part is
inverted by a finite Neumann series. By induction on the word length this
produces analytic coefficient functions on a fixed smaller box, with the
canonical Taylor normalization and uniform Gevrey bounds.
Source: `06-additive.tex:743–765,791–811`.
-/

noncomputable section

namespace Hilbert16.AdditivePrimitives

open Set Filter MeasureTheory Polynomial Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology Real BigOperators

section Weights

/-- An integer multiple of a rational with denominator dividing `D`. -/
def intScale (D : ℕ) (r : ℚ) : ℤ := r.num * ((D / r.den : ℕ) : ℤ)

theorem intScale_cast {D : ℕ} {r : ℚ} (h : r.den ∣ D) :
    ((intScale D r : ℤ) : ℚ) = D * r := by
  obtain ⟨c, hc⟩ := h
  have hpos : 0 < r.den := r.pos
  unfold intScale
  rw [hc, Nat.mul_div_cancel_left c hpos]
  push_cast
  rw [show (r.den : ℚ) * c * r = c * (r * r.den) by ring, Rat.mul_den_eq_num]
  ring

theorem intScale_cast_complex {D : ℕ} {r : ℚ} (h : r.den ∣ D) :
    ((intScale D r : ℤ) : ℂ) = (D : ℂ) * (r : ℂ) := by
  have h1 := congrArg (fun q : ℚ => (q : ℂ)) (intScale_cast h)
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] at h1
  exact h1

variable {S : SlowProfileList} {p length : ℕ} (A : AdditiveSlowSeries S p length)

/-- A common denominator of all profile weights and word degrees. -/
def slowDenominator : ℕ :=
  (∏ a, (additiveSlowWeight S a).den) * ∏ e, (A.degree e).den

theorem slowDenominator_pos : 0 < slowDenominator A := by
  unfold slowDenominator
  exact Nat.mul_pos (Finset.prod_pos fun a _ => (additiveSlowWeight S a).pos)
    (Finset.prod_pos fun e _ => (A.degree e).pos)

theorem den_weight_dvd (a : Fin (S.count + 1)) :
    (additiveSlowWeight S a).den ∣ slowDenominator A :=
  Dvd.dvd.mul_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)) _

theorem den_degree_dvd (e : Fin length) : (A.degree e).den ∣ slowDenominator A :=
  Dvd.dvd.mul_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _

/-- Integer profile weights. -/
def profileWeights : Fin (S.count + 1) → ℤ :=
  fun a => intScale (slowDenominator A) (additiveSlowWeight S a)

/-- Weights on all slots: ordinary parameters have weight zero. -/
def fullWeights : Fin (S.count + 1 + p) → ℤ := Fin.append (profileWeights A) 0

/-- Integer word degrees. -/
def degreeScale (e : Fin length) : ℤ := intScale (slowDenominator A) (A.degree e)

/-- The resonant frequency of the word `[i,k)` at slow order `j`. -/
def resonantFrequency (i k j : ℕ) : ℤ :=
  (slowDenominator A : ℤ) * j -
    ∑ e : Fin length, if i ≤ e.val ∧ e.val < k then degreeScale A e else 0

theorem profileWeights_cast (a : Fin (S.count + 1)) :
    ((profileWeights A a : ℤ) : ℂ) = (slowDenominator A : ℂ) * ((additiveSlowWeight S a : ℚ) : ℂ) :=
  intScale_cast_complex (den_weight_dvd A a)

theorem profileWeights_cast_rat (a : Fin (S.count + 1)) :
    ((profileWeights A a : ℤ) : ℚ) = (slowDenominator A : ℚ) * additiveSlowWeight S a :=
  intScale_cast (den_weight_dvd A a)

theorem resonantFrequency_cast (i k j : ℕ) :
    ((resonantFrequency A i k j : ℤ) : ℚ) =
      -((slowDenominator A : ℚ) * (slowWordDegree A.degree i k - j)) := by
  unfold resonantFrequency slowWordDegree
  have h : ∀ e : Fin length,
      (((if i ≤ e.val ∧ e.val < k then degreeScale A e else 0 : ℤ)) : ℚ) =
        (slowDenominator A : ℚ) * (if i ≤ e.val ∧ e.val < k then A.degree e else 0) := by
    intro e
    split_ifs
    · exact intScale_cast (den_degree_dvd A e)
    · simp
  push_cast [h]
  rw [← Finset.mul_sum]
  ring

theorem resonantFrequency_cast_complex (i k j : ℕ) :
    ((resonantFrequency A i k j : ℤ) : ℂ) =
      -((slowDenominator A : ℂ) * ((slowWordDegree A.degree i k : ℚ) - j : ℂ)) := by
  have h1 := congrArg (fun q : ℚ => (q : ℂ)) (resonantFrequency_cast A i k j)
  simp only [Rat.cast_intCast, Rat.cast_neg, Rat.cast_mul, Rat.cast_natCast, Rat.cast_sub] at h1
  exact h1

/-- The circle action generates the slow profile Euler operator. -/
theorem torusEuler_fullWeights (f : ComplexSpace (S.count + 1 + p) → ℂ)
    (x : ComplexSpace (S.count + 1 + p)) :
    torusEuler (fullWeights A) f x =
      (slowDenominator A : ℂ) * slowProfileEuler (additiveSlowWeight S) f x := by
  unfold torusEuler slowProfileEuler coordDeriv
  rw [Fin.sum_univ_add, Finset.mul_sum]
  simp only [fullWeights, Fin.append_left, Fin.append_right, Pi.zero_apply, Int.cast_zero,
    zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [profileWeights_cast]; ring

theorem torusAct_fullWeights_castAdd (θ : ℝ) (x : ComplexSpace (S.count + 1 + p))
    (a : Fin (S.count + 1)) :
    torusAct (fullWeights A) θ x (Fin.castAdd p a) =
      circleChar (profileWeights A a) θ * x (Fin.castAdd p a) := by
  simp [torusAct, fullWeights]

theorem torusAct_fullWeights_natAdd (θ : ℝ) (x : ComplexSpace (S.count + 1 + p)) (b : Fin p) :
    torusAct (fullWeights A) θ x (Fin.natAdd (S.count + 1) b) = x (Fin.natAdd (S.count + 1) b) := by
  simp [torusAct, fullWeights]

theorem torusAct_fullWeights_append (θ : ℝ) (X : ComplexSpace (S.count + 1)) (η : ComplexSpace p) :
    torusAct (fullWeights A) θ (Fin.append X η) = Fin.append (torusAct (profileWeights A) θ X) η := by
  funext i
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · rw [torusAct_fullWeights_castAdd]; simp [torusAct]
  · rw [torusAct_fullWeights_natAdd]; simp

end Weights

section Box

variable {S : SlowProfileList} {p length : ℕ} (A : AdditiveSlowSeries S p length)

/-- The common smaller box of the formal primitives. -/
def formalBox : Set (ComplexSpace (S.count + 1 + p)) :=
  {x | ‖fun a : Fin (S.count + 1) => x (Fin.castAdd p a)‖ < A.profileRadius / 2 ∧
    ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ <
      A.parameterRadius / 2}

/-- The box of the slow coefficients. -/
def coefficientBox : Set (ComplexSpace (S.count + 1 + p)) :=
  {x | ‖fun a : Fin (S.count + 1) => x (Fin.castAdd p a)‖ < A.profileRadius ∧
    ‖(fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter‖ < A.parameterRadius}

theorem formalBox_subset : formalBox A ⊆ coefficientBox A := by
  intro x hx
  exact ⟨hx.1.trans (by linarith [A.profileRadius_positive]),
    hx.2.trans (by linarith [A.parameterRadius_positive])⟩

theorem isOpen_formalBox : IsOpen (formalBox A) := by
  have h1 : Continuous fun x : ComplexSpace (S.count + 1 + p) =>
      fun a : Fin (S.count + 1) => x (Fin.castAdd p a) :=
    continuous_pi fun a => continuous_apply _
  have h2 : Continuous fun x : ComplexSpace (S.count + 1 + p) =>
      (fun a : Fin p => x (Fin.natAdd (S.count + 1) a)) - A.parameterCenter :=
    (continuous_pi fun a => continuous_apply _).sub continuous_const
  exact (isOpen_lt (continuous_norm.comp h1) continuous_const).inter
    (isOpen_lt (continuous_norm.comp h2) continuous_const)

theorem torusInvariant_formalBox : TorusInvariant (fullWeights A) (formalBox A) := by
  intro θ x hx
  have hprof : (fun a : Fin (S.count + 1) => torusAct (fullWeights A) θ x (Fin.castAdd p a)) =
      torusAct (profileWeights A) θ (fun a => x (Fin.castAdd p a)) := by
    funext a; rw [torusAct_fullWeights_castAdd]; rfl
  have hpar : (fun a : Fin p => torusAct (fullWeights A) θ x (Fin.natAdd (S.count + 1) a)) =
      fun a => x (Fin.natAdd (S.count + 1) a) := by
    funext b; rw [torusAct_fullWeights_natAdd]
  refine ⟨?_, ?_⟩
  · show ‖fun a : Fin (S.count + 1) => torusAct (fullWeights A) θ x (Fin.castAdd p a)‖ < _
    rw [hprof, norm_torusAct]; exact hx.1
  · show ‖(fun a : Fin p => torusAct (fullWeights A) θ x (Fin.natAdd (S.count + 1) a)) -
      A.parameterCenter‖ < _
    rw [hpar]; exact hx.2

theorem append_mem_formalBox {X : ComplexSpace (S.count + 1)} {η : ComplexSpace p}
    (hX : X ∈ Metric.ball (0 : ComplexSpace (S.count + 1)) (A.profileRadius / 2))
    (hη : ‖η - A.parameterCenter‖ < A.parameterRadius / 2) :
    (Fin.append X η : ComplexSpace (S.count + 1 + p)) ∈ formalBox A := by
  refine ⟨?_, ?_⟩
  · have : (fun a : Fin (S.count + 1) => (Fin.append X η : ComplexSpace (S.count + 1 + p))
        (Fin.castAdd p a)) = X := by funext a; simp
    rw [this]; simpa using hX
  · have : (fun a : Fin p => (Fin.append X η : ComplexSpace (S.count + 1 + p))
        (Fin.natAdd (S.count + 1) a)) = η := by funext a; simp
    rw [this]; exact hη

end Box

section Coefficients

variable {S : SlowProfileList} {p length : ℕ} (A : AdditiveSlowSeries S p length)

/-- The forcing of the word starting at `e`: the convolution of `c_e` with the
coefficients of the shorter word. -/
def formalForcing (e : Fin length) (c : ℕ → ℕ → ComplexSpace (S.count + 1 + p) → ℂ)
    (j l : ℕ) (y : ComplexSpace (S.count + 1 + p)) : ℂ :=
  ∑ a ∈ Finset.range (j + 1), A.coefficient e a y * c (j - a) l y

/-- Logarithmic coefficients of the canonical primitive of the subword of length `d`
ending at `k`, at slow order `j`. -/
def formalCoef : ℕ → ℕ → ℕ → ℕ → ComplexSpace (S.count + 1 + p) → ℂ
  | 0, _, j, l => fun _ => if j = 0 ∧ l = 0 then 1 else 0
  | d + 1, k, j, l =>
    if h : k - (d + 1) < length then
      stepFn (fullWeights A) (slowDenominator A) length (resonantFrequency A (k - (d + 1)) k j)
        (formalForcing A ⟨k - (d + 1), h⟩ (formalCoef d k) j) l
    else fun _ => 0

theorem formalCoef_succ {d k : ℕ} (h : k - (d + 1) < length) (j l : ℕ) :
    formalCoef A (d + 1) k j l =
      stepFn (fullWeights A) (slowDenominator A) length (resonantFrequency A (k - (d + 1)) k j)
        (formalForcing A ⟨k - (d + 1), h⟩ (formalCoef A d k) j) l := by
  rw [formalCoef, dif_pos h]

theorem formalCoef_vanish : ∀ (d k j l : ℕ), d < l → formalCoef A d k j l = fun _ => 0
  | 0, k, j, l, h => by
    funext x
    simp [formalCoef, show l ≠ 0 by omega]
  | d + 1, k, j, l, h => by
    unfold formalCoef
    split_ifs with hk
    · refine stepFn_eq_zero _ _ _ (d := d) (fun l' hl' => ?_) h
      funext y
      simp [formalForcing, formalCoef_vanish d k _ l' hl']
    · rfl

theorem analyticOnNhd_coefficient (e : Fin length) (a : ℕ) :
    AnalyticOnNhd ℂ (A.coefficient e a) (formalBox A) :=
  (A.analytic e a).mono (formalBox_subset A)

theorem analyticOnNhd_formalForcing (e : Fin length)
    {c : ℕ → ℕ → ComplexSpace (S.count + 1 + p) → ℂ}
    (hc : ∀ j l, AnalyticOnNhd ℂ (c j l) (formalBox A)) (j l : ℕ) :
    AnalyticOnNhd ℂ (formalForcing A e c j l) (formalBox A) := by
  intro y hy
  unfold formalForcing
  exact Finset.analyticAt_fun_sum _ fun a _ =>
    (analyticOnNhd_coefficient A e a y hy).mul (hc _ _ y hy)

theorem analyticOnNhd_formalCoef : ∀ (d k j l : ℕ),
    AnalyticOnNhd ℂ (formalCoef A d k j l) (formalBox A)
  | 0, _, _, _ => by
    unfold formalCoef; exact analyticOnNhd_const
  | d + 1, k, j, l => by
    unfold formalCoef
    split_ifs with hk
    · exact analyticOnNhd_stepFn (isOpen_formalBox A) (torusInvariant_formalBox A) _ _ _
        (fun l' => analyticOnNhd_formalForcing A _
          (fun j' l'' => analyticOnNhd_formalCoef d k j' l'') j l') l
    · exact analyticOnNhd_const

/-- The formal primitive of the consecutive subword `[i,k)` at slow order `j`. -/
def formalPolynomial (i k j : ℕ) (x : ComplexSpace (S.count + 1 + p)) : ℂ[X] :=
  if i ≤ k then ∑ l ∈ Finset.range (k - i + 1), monomial l (formalCoef A (k - i) k j l x) else 0

theorem formalPolynomial_coeff {i k : ℕ} (hik : i ≤ k) (j : ℕ) (x : ComplexSpace (S.count + 1 + p))
    (l : ℕ) : (formalPolynomial A i k j x).coeff l = formalCoef A (k - i) k j l x := by
  simp only [formalPolynomial, if_pos hik, finset_sum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hl
  · rfl
  · rw [formalCoef_vanish A _ _ _ _ (by simp at hl; omega)]

theorem formalPolynomial_natDegree (i k j : ℕ) (x : ComplexSpace (S.count + 1 + p)) :
    (formalPolynomial A i k j x).natDegree ≤ k - i := by
  unfold formalPolynomial
  split_ifs
  · exact natDegree_sum_le_of_forall_le _ _ fun l hl =>
      (natDegree_monomial_le _).trans (by simp at hl; omega)
  · simp

theorem formalForcing_eq (e : Fin length) {k : ℕ} (hek : e.val < k) (j l : ℕ)
    (x : ComplexSpace (S.count + 1 + p)) :
    (slowWordForcing A (formalPolynomial A) e k j x).coeff l =
      formalForcing A e (formalCoef A (k - e.val - 1) k) j l x := by
  simp only [slowWordForcing, finset_sum_coeff, coeff_C_mul, formalForcing]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [formalPolynomial_coeff A (by omega : e.val + 1 ≤ k), Nat.sub_sub]

theorem formalCoef_word (e : Fin length) {k : ℕ} (hek : e.val < k) (j l : ℕ) :
    formalCoef A (k - e.val) k j l =
      stepFn (fullWeights A) (slowDenominator A) length (resonantFrequency A e.val k j)
        (formalForcing A e (formalCoef A (k - e.val - 1) k) j) l := by
  obtain ⟨d, hd⟩ : ∃ d, k - e.val = d + 1 := ⟨k - e.val - 1, by omega⟩
  have hd' : k - e.val - 1 = d := by omega
  have he : k - (d + 1) = e.val := by omega
  have h : k - (d + 1) < length := by rw [he]; exact e.isLt
  rw [hd', hd, formalCoef_succ A h]
  have hfin : (⟨k - (d + 1), h⟩ : Fin length) = e := Fin.ext he
  rw [hfin]
  simp only [he]

end Coefficients

section Bounds

variable {S : SlowProfileList} {p length : ℕ} (A : AdditiveSlowSeries S p length)

/-- The Gevrey constant after one more letter. -/
def gevreyStep (C M : ℝ) (L : ℕ) (G : ℝ) : ℝ := 2 * M * ((L : ℝ) + 2) * (max (max C G) 1) ^ 2

/-- Gevrey constants by word length. -/
def gevreyConst : ℕ → ℝ
  | 0 => 1
  | d + 1 => gevreyStep A.constant (stepConstant (slowDenominator A) length) length (gevreyConst d)

theorem one_le_gevreyConst : ∀ d, 1 ≤ gevreyConst A d
  | 0 => le_rfl
  | d + 1 => by
    unfold gevreyConst gevreyStep
    have hM := one_le_stepConstant (slowDenominator A) length
    have hH : 1 ≤ max (max A.constant (gevreyConst A d)) 1 := le_max_right _ _
    have hH2 : 1 ≤ (max (max A.constant (gevreyConst A d)) 1) ^ 2 := one_le_pow₀ hH
    have hL : (1 : ℝ) ≤ (length : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) length]
    have h1 : (1 : ℝ) ≤ 2 * stepConstant (slowDenominator A) length := by linarith
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 2 * stepConstant (slowDenominator A) length * ((length : ℝ) + 2) *
          (max (max A.constant (gevreyConst A d)) 1) ^ 2 := by
        gcongr

theorem factorial_mul_factorial_le {a j : ℕ} (h : a ≤ j) :
    (a.factorial : ℝ) * ((j - a).factorial : ℝ) ≤ (j.factorial : ℝ) := by
  have := Nat.le_of_dvd (Nat.factorial_pos j) (Nat.factorial_mul_factorial_dvd_factorial h)
  exact_mod_cast this

theorem gevrey_absorb {M H : ℝ} (hM : 1 ≤ M) (hH : 1 ≤ H) (j : ℕ) :
    M * ((j + 1 : ℕ) : ℝ) * H ^ (j + 2) ≤ (2 * M * H ^ 2) ^ (j + 1) := by
  have h1 : ((j + 1 : ℕ) : ℝ) ≤ 2 ^ (j + 1) := by
    have := Nat.lt_two_pow_self (n := j + 1)
    exact_mod_cast this.le
  have h2 : M ≤ M ^ (j + 1) := le_self_pow₀ hM (Nat.succ_ne_zero j)
  have h3 : H ^ (j + 2) ≤ H ^ (2 * (j + 1)) := pow_le_pow_right₀ hH (by omega)
  have hM0 : 0 ≤ M := by linarith
  have hH0 : 0 ≤ H ^ (j + 2) := by positivity
  calc M * ((j + 1 : ℕ) : ℝ) * H ^ (j + 2) ≤ M ^ (j + 1) * 2 ^ (j + 1) * H ^ (2 * (j + 1)) := by
        gcongr
    _ = (2 * M * H ^ 2) ^ (j + 1) := by rw [mul_pow, mul_pow, ← pow_mul]; ring

theorem formalCoef_bound : ∀ (d k j : ℕ), d ≤ k → k ≤ length →
    ∀ x ∈ formalBox A, ∑ l ∈ Finset.range (d + 1), ‖formalCoef A d k j l x‖ ≤
      gevreyConst A d ^ (j + 1) * (j.factorial : ℝ)
  | 0, k, j, _, _, x, _ => by
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, formalCoef, gevreyConst, one_pow,
      one_mul]
    have : (1 : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_pos j
    split_ifs
    · simpa using this
    · simp
  | d + 1, k, j, hdk, hk, x, hx => by
    have he : k - (d + 1) < length := by omega
    simp_rw [formalCoef_succ A he]
    set e : Fin length := ⟨k - (d + 1), he⟩
    set F := formalForcing A e (formalCoef A d k) j with hFdef
    set H := max (max A.constant (gevreyConst A d)) 1 with hHdef
    have hH1 : 1 ≤ H := le_max_right _ _
    have hCH : A.constant ≤ H := (le_max_left _ _).trans (le_max_left _ _)
    have hGH : gevreyConst A d ≤ H := (le_max_right _ _).trans (le_max_left _ _)
    set Φ : ℝ := ((j + 1 : ℕ) : ℝ) * H ^ (j + 2) * (j.factorial : ℝ) with hΦ
    have hΦ0 : 0 ≤ Φ := by positivity
    have hcoef : ∀ j' l', ∀ y ∈ formalBox A, ‖formalCoef A d k j' l' y‖ ≤
        gevreyConst A d ^ (j' + 1) * (j'.factorial : ℝ) := by
      intro j' l' y hy
      by_cases hl : l' ≤ d
      · refine le_trans ?_ (formalCoef_bound d k j' (by omega) hk y hy)
        exact Finset.single_le_sum (f := fun l => ‖formalCoef A d k j' l y‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
      · rw [formalCoef_vanish A d k j' l' (by omega)]
        simp only [norm_zero]
        have := one_le_gevreyConst A d
        positivity
    have hF : ∀ l', ∀ y ∈ formalBox A, ‖F l' y‖ ≤ Φ := by
      intro l' y hy
      have hyA : y ∈ coefficientBox A := formalBox_subset A hy
      calc ‖F l' y‖
          ≤ ∑ a ∈ Finset.range (j + 1),
            ‖A.coefficient e a y‖ * ‖formalCoef A d k (j - a) l' y‖ := by
            simp only [hFdef, formalForcing]
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            simp only [norm_mul]
        _ ≤ ∑ a ∈ Finset.range (j + 1), H ^ (j + 2) * (j.factorial : ℝ) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [Finset.mem_range] at ha
          have hca := A.gevrey e a y hyA.1 hyA.2
          have hc0 := hcoef (j - a) l' y hy
          have hG0 : 0 ≤ gevreyConst A d := by linarith [one_le_gevreyConst A d]
          calc ‖A.coefficient e a y‖ * ‖formalCoef A d k (j - a) l' y‖
              ≤ (A.constant ^ (a + 1) * (a.factorial : ℝ)) *
                  (gevreyConst A d ^ (j - a + 1) * ((j - a).factorial : ℝ)) :=
                mul_le_mul hca hc0 (norm_nonneg _)
                  (mul_nonneg (pow_nonneg A.constant_positive.le _) (Nat.cast_nonneg _))
            _ ≤ (H ^ (a + 1) * (a.factorial : ℝ)) * (H ^ (j - a + 1) * ((j - a).factorial : ℝ)) := by
                gcongr
                · exact A.constant_positive.le
            _ = H ^ (j + 2) * ((a.factorial : ℝ) * ((j - a).factorial : ℝ)) := by
                rw [show j + 2 = (a + 1) + (j - a + 1) by omega, pow_add]; ring
            _ ≤ H ^ (j + 2) * (j.factorial : ℝ) := by
                gcongr; exact factorial_mul_factorial_le (by omega)
        _ = Φ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hΦ]; push_cast; ring
    set M := stepConstant (slowDenominator A) length
    have hM := one_le_stepConstant (slowDenominator A) length
    have hstep : ∀ l ∈ Finset.range (d + 1 + 1), ‖stepFn (fullWeights A) (slowDenominator A) length
        (resonantFrequency A (k - (d + 1)) k j) F l x‖ ≤ M * Φ := by
      intro l hl
      rw [Finset.mem_range] at hl
      exact norm_stepFn_le (torusInvariant_formalBox A) _ _ _ hΦ0 hF (by omega) hx
    calc _ ≤ ∑ l ∈ Finset.range (d + 1 + 1), M * Φ := Finset.sum_le_sum hstep
      _ = ((d + 2 : ℕ) : ℝ) * (M * Φ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((length : ℝ) + 2) * (M * Φ) := by
          gcongr
          have : d + 2 ≤ length + 2 := by omega
          exact_mod_cast this
      _ = (M * ((length : ℝ) + 2)) * ((j + 1 : ℕ) : ℝ) * H ^ (j + 2) * (j.factorial : ℝ) := by
          rw [hΦ]; ring
      _ ≤ (2 * (M * ((length : ℝ) + 2)) * H ^ 2) ^ (j + 1) * (j.factorial : ℝ) := by
          gcongr
          refine gevrey_absorb ?_ hH1 j
          have : (1 : ℝ) ≤ (length : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) length]
          nlinarith
      _ = gevreyConst A (d + 1) ^ (j + 1) * (j.factorial : ℝ) := by
          simp only [gevreyConst, gevreyStep, hHdef]
          ring

end Bounds

section Equation

variable {S : SlowProfileList} {p length : ℕ} (A : AdditiveSlowSeries S p length)

theorem formalForcing_vanish (e : Fin length) (d j : ℕ) (k : ℕ) {l : ℕ} (hl : d < l) :
    formalForcing A e (formalCoef A d k) j l = fun _ => 0 := by
  funext y
  simp [formalForcing, formalCoef_vanish A d k _ l hl]

/-- The formal primitives solve the triangular resonance equations. -/
theorem formal_equation (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length) (j l : ℕ)
    {x : ComplexSpace (S.count + 1 + p)} (hx : x ∈ formalBox A) :
    ((slowWordDegree A.degree e.val k : ℂ) - (j : ℂ)) * (formalPolynomial A e.val k j x).coeff l +
      slowProfileEuler (additiveSlowWeight S)
        (fun y => (formalPolynomial A e.val k j y).coeff l) x +
      ((l + 1 : ℕ) : ℂ) * (formalPolynomial A e.val k j x).coeff (l + 1) =
        (slowWordForcing A (formalPolynomial A) e k j x).coeff l := by
  have hcoef : ∀ l', (fun y => (formalPolynomial A e.val k j y).coeff l') =
      formalCoef A (k - e.val) k j l' := by
    intro l'; funext y; exact formalPolynomial_coeff A hek.le j y l'
  rw [hcoef l, formalPolynomial_coeff A hek.le, formalPolynomial_coeff A hek.le,
    formalForcing_eq A e hek]
  simp only [formalCoef_word A e hek]
  set F := formalForcing A e (formalCoef A (k - e.val - 1) k) j with hFdef
  have hF : ∀ l', AnalyticOnNhd ℂ (F l') (formalBox A) := fun l' =>
    analyticOnNhd_formalForcing A e (fun j' l'' => analyticOnNhd_formalCoef A _ k j' l'') j l'
  have hvan : ∀ l', length < l' → F l' = fun _ => 0 := fun l' hl' =>
    formalForcing_vanish A e _ j k (by omega)
  have h := stepFn_equation (isOpen_formalBox A) (torusInvariant_formalBox A)
    (slowDenominator A) length (resonantFrequency A e.val k j) hF hvan l hx
  rw [torusEuler_fullWeights, resonantFrequency_cast_complex] at h
  have hD : (slowDenominator A : ℂ) ≠ 0 := by exact_mod_cast (slowDenominator_pos A).ne'
  apply mul_left_cancel₀ hD
  linear_combination h

end Equation

section Canonical

variable {S : SlowProfileList} {p length : ℕ} (A : AdditiveSlowSeries S p length)

theorem wordFrequency_append {m : ℕ} (W : Fin m → ℤ) (u v : List (Fin m)) :
    wordFrequency W (u ++ v) = wordFrequency W u + wordFrequency W v := by
  simp [wordFrequency]

theorem wordFrequency_replicate {m : ℕ} (W : Fin m → ℤ) (n : ℕ) (i : Fin m) :
    wordFrequency W (List.replicate n i) = n * W i := by
  simp [wordFrequency, List.map_replicate, List.sum_replicate]

theorem wordFrequency_flatMap {m : ℕ} (W : Fin m → ℤ) (g : Fin m → List (Fin m)) :
    ∀ l : List (Fin m), wordFrequency W (l.flatMap g) = (l.map fun i => wordFrequency W (g i)).sum
  | [] => by simp [wordFrequency]
  | i :: l => by
    rw [List.flatMap_cons, wordFrequency_append, wordFrequency_flatMap W g l, List.map_cons,
      List.sum_cons]

theorem wordFrequency_profileWord {m : ℕ} (W : Fin m → ℤ) (μ : Fin m → ℕ) :
    wordFrequency W ((List.finRange m).flatMap fun i => List.replicate (μ i) i) =
      ∑ i, (μ i : ℤ) * W i := by
  rw [wordFrequency_flatMap, Fin.sum_univ_def]
  simp [wordFrequency_replicate]

theorem profileTaylorPolynomial_coeff' {s q : ℕ} (bound : ℕ) (μ : Fin s → ℕ)
    (f : ComplexSpace (s + q) → ℂ[X]) (η : ComplexSpace q) (l : ℕ) :
    (profileTaylorPolynomial bound μ f η).coeff l =
      if l ≤ bound then profileTaylorCoefficient μ (fun x => (f x).coeff l) η else 0 := by
  simp only [profileTaylorPolynomial, finset_sum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_iff]

theorem profileTaylorCoefficient_zero {s q : ℕ} (μ : Fin s → ℕ) (η : ComplexSpace q) :
    profileTaylorCoefficient μ (fun _ : ComplexSpace (s + q) => (0 : ℂ)) η = 0 := by
  simp [profileTaylorCoefficient, complexProfileJet_zero_fun]

theorem analyticOnNhd_append_slice (η : ComplexSpace p) :
    AnalyticOnNhd ℂ (fun X : ComplexSpace (S.count + 1) =>
      (Fin.append X η : ComplexSpace (S.count + 1 + p))) Set.univ := by
  intro X _
  refine AnalyticAt.pi fun i => ?_
  refine Fin.addCases (fun a => ?_) (fun b => ?_) i
  · simp only [Fin.append_left]
    exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (S.count + 1) => ℂ) a).analyticAt X
  · simp only [Fin.append_right]
    exact analyticAt_const

/-- The formal primitives have the canonical Taylor normalization. -/
theorem formal_canonical (e : Fin length) {k : ℕ} (hek : e.val < k) (hk : k ≤ length) (j : ℕ)
    (μ : Fin (S.count + 1) → ℕ) (η : ComplexSpace p)
    (hη : ‖η - A.parameterCenter‖ < A.parameterRadius / 2) :
    profileTaylorPolynomial (k - e.val) μ (formalPolynomial A e.val k j) η =
      rationalResonanceInverse
        ((∑ a, additiveSlowWeight S a * (μ a : ℚ)) + slowWordDegree A.degree e.val k - j)
        (profileTaylorPolynomial (k - e.val) μ (slowWordForcing A (formalPolynomial A) e k j) η) := by
  set word := (List.finRange (S.count + 1)).flatMap (fun i => List.replicate (μ i) i) with hword
  set N := wordFrequency (profileWeights A) word with hN
  set n := resonantFrequency A e.val k j with hn
  set D := slowDenominator A with hD
  set lam : ℚ := (∑ a, additiveSlowWeight S a * (μ a : ℚ)) + slowWordDegree A.degree e.val k - j
    with hlam
  set F := formalForcing A e (formalCoef A (k - e.val - 1) k) j with hFdef
  set U' := Metric.ball (0 : ComplexSpace (S.count + 1)) (A.profileRadius / 2) with hU'
  set Pμ : ℂ := ∏ i : Fin (S.count + 1), ((μ i).factorial : ℂ) with hPμ
  have hι : ∀ θ X, torusAct (fullWeights A) θ (Fin.append X η) =
      Fin.append (torusAct (profileWeights A) θ X) η :=
    fun θ X => torusAct_fullWeights_append A θ X η
  have hU'o : IsOpen U' := Metric.isOpen_ball
  have hU'i : TorusInvariant (profileWeights A) U' := torusInvariant_ball _ _
  have h0 : (0 : ComplexSpace (S.count + 1)) ∈ U' :=
    Metric.mem_ball_self (half_pos A.profileRadius_positive)
  have hfix : ∀ θ, torusAct (profileWeights A) θ 0 = 0 := by
    intro θ; funext i; simp [torusAct]
  have hmaps : Set.MapsTo (fun X : ComplexSpace (S.count + 1) =>
      (Fin.append X η : ComplexSpace (S.count + 1 + p))) U' (formalBox A) :=
    fun X hX => append_mem_formalBox A hX hη
  have hF : ∀ l', AnalyticOnNhd ℂ (F l') (formalBox A) := fun l' =>
    analyticOnNhd_formalForcing A e (fun j' l'' => analyticOnNhd_formalCoef A _ k j' l'') j l'
  have hF' : ∀ l', AnalyticOnNhd ℂ (fun X => F l' (Fin.append X η)) U' := fun l' =>
    (hF l').comp ((analyticOnNhd_append_slice η).mono (Set.subset_univ _)) hmaps
  -- Taylor coefficients of the forcing
  set t : ℕ → ℂ := fun l' => complexProfileJet word (fun X => F l' (Fin.append X η)) 0 / Pμ
    with ht
  have hforce : ∀ l', (profileTaylorPolynomial (k - e.val) μ
      (slowWordForcing A (formalPolynomial A) e k j) η).coeff l' = t l' := by
    intro l'
    rw [profileTaylorPolynomial_coeff']
    have hfun : (fun x => (slowWordForcing A (formalPolynomial A) e k j x).coeff l') = F l' := by
      funext x; exact formalForcing_eq A e hek j l' x
    rw [hfun]
    split_ifs with hl
    · rfl
    · have hz : F l' = fun _ => 0 := formalForcing_vanish A e _ j k (by omega)
      symm
      simp only [ht, hz, complexProfileJet_zero_fun, zero_div]
  -- Taylor coefficients of the primitive
  have hprim : ∀ l, (profileTaylorPolynomial (k - e.val) μ (formalPolynomial A e.val k j) η).coeff l =
      (if l = 0 then 0 else (if N = n then 1 else 0) * t (l - 1) / (l : ℂ)) +
        ∑ q ∈ Finset.range (length + 1), (-1 : ℂ) ^ q * descRatio l q *
          (invMultiplier D n N ^ (q + 1) * t (l + q)) := by
    intro l
    rw [profileTaylorPolynomial_coeff']
    have hfun : (fun x => (formalPolynomial A e.val k j x).coeff l) =
        stepFn (fullWeights A) D length n F l := by
      funext x; rw [formalPolynomial_coeff A hek.le, formalCoef_word A e hek]
    have hval : profileTaylorCoefficient μ (fun x => (formalPolynomial A e.val k j x).coeff l) η =
        (if l = 0 then 0 else (if N = n then 1 else 0) * t (l - 1) / (l : ℂ)) +
          ∑ q ∈ Finset.range (length + 1), (-1 : ℂ) ^ q * descRatio l q *
            (invMultiplier D n N ^ (q + 1) * t (l + q)) := by
      rw [hfun]
      unfold profileTaylorCoefficient
      rw [← hword, stepFn_comp hι, jet_stepFn_fixed hU'o hU'i D length n hF' l word h0 hfix]
      rw [add_div, Finset.sum_div]
      congr 1
      · split_ifs with hl0 hNn'
        · simp
        · simp only [ht]; ring
        · simp
      · refine Finset.sum_congr rfl fun q _ => ?_
        simp only [ht]; ring
    rw [← hval]
    split_ifs with hl
    · rfl
    · rw [hfun]
      have hz : stepFn (fullWeights A) D length n F l = fun _ => 0 := by
        rw [← formalCoef_word A e hek j l]
        exact formalCoef_vanish A _ k j l (by omega)
      rw [hz, profileTaylorCoefficient_zero]
  -- the resonance parameter
  have hDpos : (0 : ℚ) < D := by exact_mod_cast slowDenominator_pos A
  have hNn : ((N - n : ℤ) : ℚ) = (D : ℚ) * lam := by
    rw [Int.cast_sub, hN, hword, wordFrequency_profileWord, hn, resonantFrequency_cast, hlam]
    push_cast
    simp only [profileWeights_cast_rat]
    have hsum : ∑ x, ((μ x : ℕ) : ℚ) * ((slowDenominator A : ℚ) * additiveSlowWeight S x) =
        (D : ℚ) * ∑ a, additiveSlowWeight S a * (μ a : ℚ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hsum]
    ring
  apply Polynomial.ext
  intro l
  rw [hprim]
  by_cases hres : lam = 0
  · have hNeq : N = n := by
      have : ((N - n : ℤ) : ℚ) = 0 := by rw [hNn, hres, mul_zero]
      exact_mod_cast sub_eq_zero.mp (by exact_mod_cast this)
    have hmult : invMultiplier D n N = 0 := by simp [invMultiplier, hNeq]
    rw [hres, rationalResonanceInverse, if_pos rfl]
    simp only [hmult, zero_pow (Nat.succ_ne_zero _), zero_mul, mul_zero, Finset.sum_const_zero,
      add_zero, if_pos hNeq, one_mul]
    simp only [zeroConstantPrimitive, finset_sum_coeff, coeff_monomial]
    rcases Nat.eq_zero_or_pos l with hl | hl
    · subst hl; simp
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      rw [if_neg (Nat.succ_ne_zero l'), Nat.add_sub_cancel]
      simp only [add_left_inj]
      rw [Finset.sum_ite_eq']
      split_ifs with hmem
      · rw [hforce]
      · rw [Finset.mem_range, not_lt] at hmem
        rw [← hforce, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  · have hNne : N ≠ n := by
      intro h
      apply hres
      have : ((N - n : ℤ) : ℚ) = 0 := by rw [h, sub_self, Int.cast_zero]
      rw [hNn] at this
      exact (mul_eq_zero.mp this).resolve_left hDpos.ne'
    have hmult : invMultiplier D n N = ((lam : ℚ) : ℂ)⁻¹ := by
      simp only [invMultiplier, if_neg hNne]
      have h1 : (((N - n : ℤ) : ℚ) : ℂ) = (D : ℂ) * ((lam : ℚ) : ℂ) := by
        rw [hNn]; push_cast; ring
      rw [show ((N - n : ℤ) : ℂ) = (((N - n : ℤ) : ℚ) : ℂ) by push_cast; ring, h1]
      have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast (slowDenominator_pos A).ne'
      have hlc : ((lam : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hres
      field_simp
    rw [rationalResonanceInverse, if_neg hres]
    simp only [if_neg hNne, zero_mul, zero_div, ite_self, zero_add, hmult]
    rw [finset_sum_coeff]
    simp only [coeff_C_mul, coeff_iterate_derivative, nsmul_eq_mul]
    set P := profileTaylorPolynomial (k - e.val) μ (slowWordForcing A (formalPolynomial A) e k j) η
      with hP
    have hdeg : P.natDegree ≤ length := by
      refine (natDegree_sum_le_of_forall_le _ _ fun l' hl' => ?_)
      exact (natDegree_monomial_le _).trans (by simp at hl'; omega)
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.succ_le_succ hdeg))]
    · refine Finset.sum_congr rfl fun q _ => ?_
      rw [hforce, descRatio_eq_descFactorial]
      push_cast
      ring
    · intro q _ hq
      rw [Finset.mem_range, not_lt] at hq
      rw [← hforce (l + q), coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

end Canonical

end Hilbert16.AdditivePrimitives

namespace Hilbert16.Blueprint.Packages

open Hilbert16.Blueprint.Elimination Hilbert16.AdditivePrimitives Polynomial

/-- The uniquely normalized formal primitives of a finite triangular word system,
constructed by the rational resonance inverse on a common smaller box.
Source: `06-additive.tex:743–765,791–811`. -/
theorem additive_formal_slow_primitives_proof {S : SlowProfileList} {p length : ℕ}
    (A : AdditiveSlowSeries S p length) : Nonempty (FormalSlowPrimitives A) := by
  have hK : 0 < ∑ d ∈ Finset.range (length + 1), gevreyConst A d := by
    refine lt_of_lt_of_le zero_lt_one ?_
    calc (1 : ℝ) ≤ gevreyConst A 0 := one_le_gevreyConst A 0
      _ ≤ _ := Finset.single_le_sum (f := gevreyConst A)
          (fun d _ => zero_le_one.trans (one_le_gevreyConst A d)) (by simp)
  refine ⟨{ profileRadius := A.profileRadius / 2
            profileRadius_positive := half_pos A.profileRadius_positive
            profileRadius_smaller := half_lt_self A.profileRadius_positive
            parameterRadius := A.parameterRadius / 2
            parameterRadius_positive := half_pos A.parameterRadius_positive
            parameterRadius_smaller := half_lt_self A.parameterRadius_positive
            polynomial := formalPolynomial A
            analytic := ?_
            empty_word := ?_
            log_degree := ?_
            equation := ?_
            canonical := ?_
            constant := ∑ d ∈ Finset.range (length + 1), gevreyConst A d
            constant_positive := hK
            gevrey := ?_ }⟩
  · intro i k j l hik _
    have h : (fun x => (formalPolynomial A i k j x).coeff l) = formalCoef A (k - i) k j l := by
      funext x; exact formalPolynomial_coeff A hik j x l
    rw [h]; exact analyticOnNhd_formalCoef A _ _ _ _
  · intro i j x _
    simp only [formalPolynomial, le_refl, if_true, Nat.sub_self, zero_add, Finset.range_one,
      Finset.sum_singleton, formalCoef]
    split_ifs <;> simp_all
  · intro i k j x _ _ _ _
    exact formalPolynomial_natDegree A i k j x
  · intro e k j l x hek hk hx1 hx2
    exact formal_equation A e hek hk j l ⟨hx1, hx2⟩
  · intro e k j μ η hek hk hη
    exact formal_canonical A e hek hk j μ η hη
  · intro i k j x hik hk hx1 hx2
    have h := formalCoef_bound A (k - i) k j (by omega) hk x ⟨hx1, hx2⟩
    simp_rw [formalPolynomial_coeff A hik]
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans (one_le_gevreyConst A _)) ?_ _) (Nat.cast_nonneg _))
    exact Finset.single_le_sum (f := gevreyConst A)
      (fun d _ => zero_le_one.trans (one_le_gevreyConst A d)) (Finset.mem_range.mpr (by omega))

#print axioms additive_formal_slow_primitives_proof

end Hilbert16.Blueprint.Packages
