import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualCriticalGraphs
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.AnalyticGraphs
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.ClockDerivatives
import Hilbert16.ScalarSubdivision.Definability
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableRational
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.GraphComposition
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.ScalarStateJets
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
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

def regularCriticalBranch_of_graphs (B : UniformBoxForm P) (n : ℕ) {θ : ℝ} (hθ : 0 < θ)
    (G : FiniteAnalyticGraphs (regularScalarCriticalSet P B n θ)) (j : Fin G.count)
    (hopen : ∀ p : Space a, IsOpen {t : ℝ | Fin.snoc p t ∈ G.base j}) :
    RegularCriticalBranch P B n θ := by
  let C : ClockBandCenter a := {
    base := G.base j
    base_definable := globallySubanalyticOn_domain (G.definable j)
    fiber_open := hopen
    center := G.function j
    center_definable := G.definable j
    center_analytic := G.analytic j }
  have hactual (q : Space (a + 1)) (hq : q ∈ C.base) :
      Fin.snoc q (C.center q) ∈ regularScalarCriticalSet P B n θ :=
    (G.covers q (G.function j q)).mpr ⟨j, hq, rfl⟩
  have hjet (q : Space (a + 1)) (hq : q ∈ C.base) (k : ℕ) :
      scalarStateJet P k (Fin.snoc q (C.center q)) =
        boxRealJet B k (Fin.init q) (q (Fin.last a)) (C.center q) := by
    simpa only [boxRealJet, Fin.init_snoc, Fin.snoc_last] using
      scalarStateJet_eq_extension P B (hactual q hq).1 k
  refine {
    center := C
    margin_positive := hθ
    clock_domain := fun q hq => ⟨C.center q, (hactual q hq).1⟩
    center_room := fun q hq => ?_
    jets_definable := ?_
    root_identity := ?_
    derivative_margin := ?_ }
  · simpa only [Fin.snoc_last] using scalarCoordinateDomain_state_bound P B (hactual q hq).1
  · intro k
    have hs : GloballySubanalyticOn C.base (fun q => scalarStateJet P k (Fin.snoc q (C.center q))) := by
      apply globallySubanalyticOn_snoc_comp
      apply globallySubanalyticOn_mono (scalarStateJet_definable P B k) C.center_definable
      intro y hy
      have hmem := (hactual (Fin.init y) hy.1).1
      rwa [← hy.2, Fin.snoc_init_self] at hmem
    exact globallySubanalyticOn_eqOn hs (fun q hq => hjet q hq k)
  · intro q hq
    rw [← hjet q hq n]
    exact (hactual q hq).2.1
  · intro q hq
    simpa only [Fin.init_snoc, Fin.snoc_last, hjet q hq (n + 1)] using (hactual q hq).2.2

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

theorem coefficient_zero_eq_actual_field (C : RegularCriticalBranch P B n θ)
    {q : Space (a + 1)} (hq : q ∈ C.center.base)
    (hphysical : Fin.snoc q (C.center.center q) ∈ scalarCoordinateDomain P) :
    C.coefficient 0 q = P.scalar (Fin.init q) (q (Fin.last a), C.center.center q) -
      q (Fin.last a) * deriv (C.center.value (Fin.init q)) (q (Fin.last a)) := by
  have hvalue := UniformBoxForm.extension_eq_coordinateValue P B (Fin.init q)
    (q (Fin.last a)) (C.center.center q)
    (by simpa only [Fin.snoc_init_self] using hphysical)
  have hscalar : scalarCoordinateValue P (Fin.snoc q (C.center.center q)) =
      P.scalar (Fin.init q) (q (Fin.last a), C.center.center q) := by
    have ht : Fin.snoc q (C.center.center q) = Fin.append (Fin.init q)
        (planeCoordinates (q (Fin.last a), C.center.center q)) := by
      rw [scalarStateTuple_eq, Fin.snoc_init_self]
    rw [ht]
    simp [scalarCoordinateValue, planeCoordinates, Fin.init_snoc, Fin.snoc_last]
  simp only [Fin.snoc_init_self] at hvalue
  rw [coefficient, if_pos rfl, C.jet_eq_extension hq 0, iteratedDeriv_zero, hvalue, hscalar]
  rfl

end RegularCriticalBranch

#print axioms regularCriticalBranch_of_graphs
#print axioms RegularCriticalBranch.jet_definable
#print axioms RegularCriticalBranch.coefficient_definable
#print axioms RegularCriticalBranch.coefficient_zero
#print axioms RegularCriticalBranch.coefficient_leading_ne_zero
#print axioms RegularCriticalBranch.coefficient_zero_eq_actual_field

end Hilbert16.ScalarSubdivision
