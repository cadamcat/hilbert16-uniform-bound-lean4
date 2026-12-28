import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ActualScalarDefinability
import Hilbert16.ScalarSubdivision.ClockBandCharts
import Hilbert16.ScalarSubdivision.CriticalBranchCoefficients
import Hilbert16.ScalarSubdivision.CriticalBranchPhysicalField
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.PhysicalRadiusCuts
import Hilbert16.ScalarSubdivision.ReflectedBoxScales
import Hilbert16.ScalarSubdivision.ReflectedScalarJets
import Hilbert16.ScalarSubdivision.ReflectedUniformBoxes
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.StateReflection
import Hilbert16.ScalarSubdivision.UniformBoxRealJets
/-! # Reflected full regular critical branches -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def reflectedClockBandCenter {a : ℕ} (C : ClockBandCenter a) : ClockBandCenter a where
  base := C.base
  base_definable := C.base_definable
  fiber_open := C.fiber_open
  center q := -C.center q
  center_definable := by
    simpa only [neg_one_mul] using globallySubanalyticOn_const_mul C.center_definable (-1)
  center_analytic q hq := (C.center_analytic q hq).neg

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
  {B : UniformBoxForm P} {n : ℕ} {θ : ℝ}

theorem scalarClockDomain_reflection (P : ScalarIdentityPiece A) (q : Space (a + 1)) :
    q ∈ scalarClockDomain (stateReflectionPiece P) ↔ q ∈ scalarClockDomain P := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨-t, (scalarCoordinateDomain_reflection P q t).mp ht⟩
  · rintro ⟨t, ht⟩
    refine ⟨-t, (scalarCoordinateDomain_reflection P q (-t)).mpr ?_⟩
    simpa only [neg_neg] using ht

theorem boxRealJet_reflection (B : UniformBoxForm P) (k : ℕ) (p : Space a) (τ t : ℝ) :
    boxRealJet (stateReflectionBox B) k p τ t =
      -((-1 : ℝ) ^ k * boxRealJet B k p τ (-t)) := by
  change (iteratedDeriv k (fun z => -B.extension p τ (-z)) (t : ℂ)).re = _
  rw [iteratedDeriv_reflected_field]
  have hpow : (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) := by push_cast; rfl
  rw [hpow, Complex.neg_re, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← Complex.ofReal_neg, boxRealJet]

/-- Reflection preserves the full extension critical-root relation and its
margin against the actual definable scale.
Source: 09-subdivision.tex:403–419,433–465. -/
def reflectedCriticalBranch (C : RegularCriticalBranch P B n θ) :
    RegularCriticalBranch (stateReflectionPiece P) (stateReflectionBox B) n θ where
  center := reflectedClockBandCenter C.center
  margin_positive := C.margin_positive
  clock_domain q hq := (scalarClockDomain_reflection P q).mpr (C.clock_domain q hq)
  center_room q hq := by
    change |-C.center.center q| < B.radius
    simpa only [abs_neg] using C.center_room q hq
  jets_definable k := by
    have h := globallySubanalyticOn_const_mul (C.jet_definable k) (-((-1 : ℝ) ^ k))
    apply globallySubanalyticOn_eqOn h
    intro q _
    simp only [reflectedClockBandCenter, boxRealJet_reflection, neg_neg,
      RegularCriticalBranch.jet, neg_mul]
  root_identity q hq := by
    change boxRealJet (stateReflectionBox B) n (Fin.init q) (q (Fin.last a)) (-C.center.center q) = 0
    rw [boxRealJet_reflection, neg_neg, C.root_identity q hq, mul_zero, neg_zero]
  derivative_margin q hq := by
    simpa only [reflectedClockBandCenter, scalarBoxScale_reflection, boxRealJet_reflection,
      neg_neg, abs_neg, abs_mul, abs_pow, abs_one, one_pow, one_mul] using C.derivative_margin q hq

theorem reflectedCriticalBranch_center (C : RegularCriticalBranch P B n θ) (q : Space (a + 1)) :
    (reflectedCriticalBranch C).center.center q = -C.center.center q := rfl

#print axioms reflectedClockBandCenter
#print axioms scalarClockDomain_reflection
#print axioms boxRealJet_reflection
#print axioms reflectedCriticalBranch

end Hilbert16.ScalarSubdivision
