import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.ActualCriticalGraphs
/-! # Actual Taylor coefficients along regular critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalyticOn)

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A regular root branch of the actual box extension on an open clock
base. Its center need not belong to the physical coordinate image.
Source: 09-subdivision.tex:403–419,433–465. -/
structure RegularCriticalBranch (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (n : ℕ) (θ : ℝ) where
  center : ClockBandCenter a
  margin_positive : 0 < θ
  clock_domain : ∀ q ∈ center.base, q ∈ scalarClockDomain P
  center_room : ∀ q ∈ center.base, |center.center q| < B.radius
  jets_definable : ∀ k : ℕ, GloballySubanalyticOn center.base
    (fun q => boxRealJet B k (Fin.init q) (q (Fin.last a)) (center.center q))
  root_identity : ∀ q ∈ center.base,
    boxRealJet B n (Fin.init q) (q (Fin.last a)) (center.center q) = 0
  derivative_margin : ∀ q ∈ center.base,
    θ * scalarBoxScale P B (Fin.init q) (q (Fin.last a)) ≤
      |boxRealJet B (n + 1) (Fin.init q) (q (Fin.last a)) (center.center q)|

namespace RegularCriticalBranch

variable {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

def jet (C : RegularCriticalBranch P B n θ) (k : ℕ) (q : Space (a + 1)) : ℝ :=
  boxRealJet B k (Fin.init q) (q (Fin.last a)) (C.center.center q)

theorem jet_definable (C : RegularCriticalBranch P B n θ) (k : ℕ) :
    GloballySubanalyticOn C.center.base (C.jet k) := C.jets_definable k

theorem base_clock_positive (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) : 0 < q (Fin.last a) := by
  obtain ⟨t, x, hx, hxy⟩ := C.clock_domain q hq
  have hclock := congrArg (fun y : Space (a + 2) => (Fin.init y) (Fin.last a)) hxy
  simp only [scalarCoordinateTuple_eq_snoc, Fin.init_snoc, Fin.snoc_last] at hclock
  rw [← hclock]
  exact P.positive_clock x hx

theorem base_mem_clockDomain (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) : q ∈ scalarClockDomain P :=
  C.clock_domain q hq

theorem jet_zero (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) : C.jet n q = 0 :=
  C.root_identity q hq

theorem jet_margin (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) :
    θ * scalarBoxScale P B (Fin.init q) (q (Fin.last a)) ≤ |C.jet (n + 1) q| :=
  C.derivative_margin q hq

theorem jet_leading_ne_zero (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) : C.jet (n + 1) q ≠ 0 := by
  have hpos := mul_pos C.margin_positive
    (scalarBoxScale_positive_onBase P B (C.base_mem_clockDomain hq))
  exact abs_pos.mp (hpos.trans_le (C.jet_margin hq))

/-- The constant term retains the full derivative of the moving center.
Source: 09-subdivision.tex:411–419. -/
def coefficient (C : RegularCriticalBranch P B n θ) (k : ℕ) (q : Space (a + 1)) : ℝ :=
  if k = 0 then C.jet 0 q - q (Fin.last a) * clockDerivative C.center.center q
  else C.jet k q / k.factorial

theorem coefficient_definable (C : RegularCriticalBranch P B n θ) (k : ℕ) :
    GloballySubanalyticOn C.center.base (C.coefficient k) := by
  unfold coefficient
  by_cases hk : k = 0
  · subst k
    simp only [ite_true]
    have ht := globallySubanalytic_polynomialGraphOn C.center.base_definable
      (MvPolynomial.X (Fin.last a))
    simp only [MvPolynomial.eval_X] at ht
    have h := globallySubanalyticOn_signed_sub (C.jet_definable 0)
      (globallySubanalyticOn_mul ht C.center.derivative_definable) 1
    have heq : (fun q : Space (a + 1) =>
        C.jet 0 q - q (Fin.last a) * deriv (C.center.value (Fin.init q)) (q (Fin.last a))) =
        (fun q : Space (a + 1) => C.jet 0 q - q (Fin.last a) * clockDerivative C.center.center q) := by
      funext q
      rfl
    have h' : GloballySubanalyticOn C.center.base
        (fun q => C.jet 0 q - q (Fin.last a) * clockDerivative C.center.center q) := by
      rw [← heq]
      simpa only [one_mul] using h
    exact h'
  · have hconstant := globallySubanalytic_polynomialGraphOn C.center.base_definable
      (MvPolynomial.C (k.factorial : ℝ))
    simpa only [if_neg hk, MvPolynomial.eval_C] using
      globallySubanalyticOn_div (C.jet_definable k) hconstant

theorem coefficient_zero (C : RegularCriticalBranch P B n θ) (hn : 0 < n)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) : C.coefficient n q = 0 := by
  simp only [coefficient, if_neg (ne_of_gt hn), C.jet_zero hq, zero_div]

theorem coefficient_leading_ne_zero (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) : C.coefficient (n + 1) q ≠ 0 := by
  simp only [coefficient, if_neg (Nat.succ_ne_zero n)]
  exact div_ne_zero (C.jet_leading_ne_zero hq) (by exact_mod_cast Nat.factorial_ne_zero (n + 1))

theorem jet_eq_extension (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base) (k : ℕ) :
    C.jet k q = (iteratedDeriv k (B.extension (Fin.init q) (q (Fin.last a)))
      (C.center.center q : ℂ)).re := rfl

end RegularCriticalBranch

end Hilbert16.ScalarSubdivision
