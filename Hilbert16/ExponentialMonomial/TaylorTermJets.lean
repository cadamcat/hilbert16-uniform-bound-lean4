import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.ScaleJets
import Hilbert16.ExponentialMonomial.SubJetBounds
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorTerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.OwningScaleFunctions
/-!
# Jets of one Taylor term

A Taylor term is a coefficient times background-atlas factors times
`exp (∑ p_l b_l)` times `exp (-∑_{l ≥ d} μ_l Z_l)`. Its jets along the
sublists of a word are bounded by the products of the factor, background and
scale jet bounds, with the binary and factorial counts of the word and the
two exponential values.
Source: 04-calculus.tex:101–109,315–354.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Products of a list of bounded smooth functions. -/
theorem subJetBound_list_prod {d : ℕ} {ι : Type*} (L : List ι) {f : ι → ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hf : ∀ i ∈ L, ContDiffOn ℝ (⊤ : ℕ∞) (f i) U)
    {x : ComplexSpace d} (hx : x ∈ U) {w : List (ComplexDerivativeSlot d)} {A : ℝ}
    (hA : ∀ i ∈ L, SubJetBound (f i) x w A) (hA1 : 1 ≤ A) :
    SubJetBound (fun y => (L.map fun i => f i y).prod) x w (((2 : ℝ) ^ w.length * A) ^ L.length) := by
  induction L with
  | nil =>
    simpa using subJetBound_const (1 : ℂ) x w
  | cons a L ih =>
    have hsm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L.map fun i => f i y).prod) U := by
      have : ∀ L' : List ι, (∀ i ∈ L', ContDiffOn ℝ (⊤ : ℕ∞) (f i) U) →
          ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L'.map fun i => f i y).prod) U := by
        intro L' hL'
        induction L' with
        | nil => simpa using contDiffOn_const
        | cons c L' ih' =>
          simpa only [List.map_cons, List.prod_cons] using
            (hL' c List.mem_cons_self).mul (ih' fun i hi => hL' i (List.mem_cons_of_mem _ hi))
      exact this L fun i hi => hf i (List.mem_cons_of_mem _ hi)
    have h := subJetBound_mul hU (hf a List.mem_cons_self) hsm hx (hA a List.mem_cons_self)
      (ih (fun i hi => hf i (List.mem_cons_of_mem _ hi)) (fun i hi => hA i (List.mem_cons_of_mem _ hi)))
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine h.mono (le_of_eq ?_)
    ring

namespace TaylorRoom

variable {C : PacketCore Tag F n b} {sign : Bool} {band : Fin m}
  {terms : List (TaylorTerm m band.val)} (R : TaylorRoom C sign band terms)

/-- The background exponent of a term. -/
def backgroundExponent (τ : TaylorTerm m band.val) (x : ComplexSpace (n + k)) : ℂ :=
  ∑ l, (τ.background l : ℂ) * (C.background sign band l).value (R.room.background l) x

/-- The rate exponent of a term. -/
def rateExponent (τ : TaylorTerm m band.val) (x : ComplexSpace (n + k)) : ℂ :=
  -∑ l ∈ Finset.univ.filter (band ≤ ·), (τ.rate l : ℂ) *
    Complex.exp ((C.logarithm sign band l).value (R.room.logarithm l) x)

/-- The jet bound of one term from factor bounds `Bf`, background bounds `B`
and scale bounds `S`. -/
def termJetBound (τ : TaylorTerm m band.val) (N : ℕ) (Bf B S : ℝ) (x : ComplexSpace (n + k)) : ℝ :=
  (2 : ℝ) ^ N * ((2 : ℝ) ^ N * ((2 : ℝ) ^ N * ‖τ.coeff‖ * ((2 : ℝ) ^ N * Bf) ^ τ.factors.length) *
    ((N.factorial : ℝ) * ((2 : ℝ) ^ N * (∑ l, (τ.background l : ℝ)) * B + 1) ^ N *
      ‖Complex.exp (R.backgroundExponent τ x)‖)) *
    ((N.factorial : ℝ) * (((2 : ℝ) ^ N) ^ 2 * (∑ l, |τ.rate l|) * S + 1) ^ N *
      ‖Complex.exp (R.rateExponent τ x)‖)

/-- Jets of one term along the sublists of a word. -/
theorem termValue_subJetBound (τ : TaylorTerm m band.val) (hτ : τ ∈ terms)
    {x : ComplexSpace (n + k)} (hx : x ∈ R.domain) (w : List (ComplexDerivativeSlot (n + k)))
    {Bf B S : ℝ} (hBf : 1 ≤ Bf) (hB : 0 ≤ B) (hS : 0 ≤ S)
    (hF : ∀ f : termFactors terms, SubJetBound (fun y => R.factorValue y f) x w Bf)
    (hbg : ∀ l, SubJetBound (fun y => (C.background sign band l).value (R.room.background l) y) x w B)
    (hsc : ∀ l, band ≤ l → SubJetBound (R.room.scaleValue l) x w S) :
    SubJetBound (fun y => R.termValue y τ hτ) x w (R.termJetBound τ w.length Bf B S x) := by
  have hroom : R.domain ⊆ R.room.domain := fun y hy => ((R.mem_domain y).mp hy).1
  have hU := R.domain_open
  have hbgs : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => (C.background sign band l).value (R.room.background l) y) R.domain := fun l =>
    ((C.background sign band l).smooth (R.room.background l)).mono
      fun y hy => ((R.room.mem_domain y).mp (hroom hy)).2 l
  have hscs : ∀ l, ContDiffOn ℝ (⊤ : ℕ∞) (R.room.scaleValue l) R.domain := fun l =>
    (R.room.scale_smooth l).mono hroom
  -- factors
  have hprod := subJetBound_list_prod τ.factors.attach (f := fun f y =>
      R.factorValue y ⟨f.1, mem_termFactors hτ f.2⟩) hU
    (fun f _ => R.factorValue_smooth _) hx (fun f _ => hF _) hBf
  have hprod_sm : ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (τ.factors.attach.map fun f =>
      R.factorValue y ⟨f.1, mem_termFactors hτ f.2⟩).prod) R.domain := by
    have : ∀ L : List {f // f ∈ τ.factors},
        ContDiffOn ℝ (⊤ : ℕ∞) (fun y => (L.map fun f =>
          R.factorValue y ⟨f.1, mem_termFactors hτ f.2⟩).prod) R.domain := by
      intro L
      induction L with
      | nil => simpa using contDiffOn_const
      | cons f L ih =>
        simpa only [List.map_cons, List.prod_cons] using
          (R.factorValue_smooth ⟨f.1, mem_termFactors hτ f.2⟩).mul ih
    exact this _
  have hcp := subJetBound_const_mul hU hprod_sm hx τ.coeff hprod
  -- background exponential
  have hb_sm : ContDiffOn ℝ (⊤ : ℕ∞) (R.backgroundExponent τ) R.domain :=
    ContDiffOn.sum fun l _ => contDiffOn_const.mul (hbgs l)
  have hb_bound : SubJetBound (R.backgroundExponent τ) x w
      ((2 : ℝ) ^ w.length * (∑ l, (τ.background l : ℝ)) * B + 1) := by
    have h := subJetBound_finset_sum Finset.univ hU (fun l _ => contDiffOn_const.mul (hbgs l)) hx
      (fun l _ => subJetBound_const_mul hU (hbgs l) hx (τ.background l : ℂ) (hbg l))
    refine h.mono ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    have : ∀ l, (2 : ℝ) ^ w.length * ‖((τ.background l : ℕ) : ℂ)‖ * B =
        (2 : ℝ) ^ w.length * (τ.background l : ℝ) * B := fun l => by
      rw [Complex.norm_natCast]
    simp only [this]
    linarith
  have hb_exp := subJetBound_exp hU hb_sm hx (by
      have : 0 ≤ (2 : ℝ) ^ w.length * (∑ l, (τ.background l : ℝ)) * B := by positivity
      linarith) hb_bound
  -- rate exponential
  have hr_sm : ContDiffOn ℝ (⊤ : ℕ∞) (R.rateExponent τ) R.domain :=
    (ContDiffOn.sum fun l _ => contDiffOn_const.mul (hscs l)).neg
  have hr_bound : SubJetBound (R.rateExponent τ) x w
      (((2 : ℝ) ^ w.length) ^ 2 * (∑ l, |τ.rate l|) * S + 1) := by
    have hsum := subJetBound_finset_sum (Finset.univ.filter (band ≤ ·)) hU
      (fun l _ => contDiffOn_const.mul (hscs l)) hx
      (fun l hl => subJetBound_const_mul hU (hscs l) hx (τ.rate l : ℂ)
        (hsc l (Finset.mem_filter.mp hl).2))
    have hneg := subJetBound_const_mul hU (ContDiffOn.sum fun l _ => contDiffOn_const.mul (hscs l))
      hx (-1 : ℂ) hsum
    have heq : (fun y => (-1 : ℂ) * ∑ l ∈ Finset.univ.filter (band ≤ ·),
        (τ.rate l : ℂ) * R.room.scaleValue l y) = R.rateExponent τ := by
      funext y
      simp only [rateExponent, CurrentRoom.scaleValue, neg_one_mul]
    rw [heq] at hneg
    refine hneg.mono ?_
    rw [norm_neg, norm_one, mul_one, Finset.mul_sum]
    have hle : ∑ l ∈ Finset.univ.filter (band ≤ ·),
        (2 : ℝ) ^ w.length * ((2 : ℝ) ^ w.length * ‖(τ.rate l : ℂ)‖ * S) ≤
        ∑ l, (2 : ℝ) ^ w.length * ((2 : ℝ) ^ w.length * ‖(τ.rate l : ℂ)‖ * S) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => by positivity)
    have heq2 : ∑ l, (2 : ℝ) ^ w.length * ((2 : ℝ) ^ w.length * ‖(τ.rate l : ℂ)‖ * S) =
        ((2 : ℝ) ^ w.length) ^ 2 * (∑ l, |τ.rate l|) * S := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      ring
    linarith
  have hr_exp := subJetBound_exp hU hr_sm hx (by
      have : 0 ≤ ((2 : ℝ) ^ w.length) ^ 2 * (∑ l, |τ.rate l|) * S := by positivity
      linarith) hr_bound
  -- assemble
  have h1 := subJetBound_mul hU (contDiffOn_const.mul hprod_sm) hb_sm.cexp hx hcp hb_exp
  have h2 := subJetBound_mul hU ((contDiffOn_const.mul hprod_sm).mul hb_sm.cexp) hr_sm.cexp hx h1
    hr_exp
  have heq : (fun y => τ.coeff * (τ.factors.attach.map fun f =>
        R.factorValue y ⟨f.1, mem_termFactors hτ f.2⟩).prod *
        Complex.exp (R.backgroundExponent τ y) * Complex.exp (R.rateExponent τ y)) =
      fun y => R.termValue y τ hτ := by
    funext y
    rfl
  rw [heq] at h2
  refine h2.mono (le_of_eq ?_)
  simp only [termJetBound, List.length_attach]

end TaylorRoom

#print axioms TaylorRoom.termValue_subJetBound

end Hilbert16.ExponentialMonomial
