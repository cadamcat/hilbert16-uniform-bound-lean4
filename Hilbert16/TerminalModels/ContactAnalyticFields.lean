import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
/-! # Bounded holomorphic fields under independent contact substitutions -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set

/-- Baseline arguments and the relative clock are independent. Zero
weights retain ordinary and state inputs without changing them. -/
def contactComplexArgumentMap {n : ℕ} (r : Fin n → ℝ)
    (z : ComplexSpace (n + 1)) : ComplexSpace n :=
  fun j => z j.castSucc * Complex.exp ((r j : ℂ) * Complex.log (1 + z (Fin.last n)))

def contactRealArgumentMap {n : ℕ} (r : Fin n → ℝ)
    (x : Space (n + 1)) : Space n :=
  fun j => x j.castSucc * (1 + x (Fin.last n)) ^ r j

def contactClockHalfPlane (n : ℕ) : Set (ComplexSpace (n + 1)) :=
  {z | -(1 / 2 : ℝ) < (z (Fin.last n)).re}

theorem contactClockHalfPlane_open (n : ℕ) : IsOpen (contactClockHalfPlane n) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply _))

theorem contactComplexArgumentMap_analytic {n : ℕ} (r : Fin n → ℝ) :
    AnalyticOnNhd ℂ (contactComplexArgumentMap r) (contactClockHalfPlane n) := by
  intro z hz
  have hclock : AnalyticAt ℂ (fun w : ComplexSpace (n + 1) => 1 + w (Fin.last n)) z :=
    analyticAt_const.add ((ContinuousLinearMap.proj _ : ComplexSpace (n + 1) →L[ℂ] ℂ).analyticAt z)
  have hslit : 1 + z (Fin.last n) ∈ Complex.slitPlane := by
    apply Or.inl
    change 0 < 1 + (z (Fin.last n)).re
    change -(1 / 2 : ℝ) < (z (Fin.last n)).re at hz
    linarith only [hz]
  apply AnalyticAt.pi
  intro j
  exact ((ContinuousLinearMap.proj j.castSucc : ComplexSpace (n + 1) →L[ℂ] ℂ).analyticAt z).mul
    ((analyticAt_const.mul (hclock.clog hslit)).cexp)

theorem contactComplexArgumentMap_zero {n : ℕ} (r : Fin n → ℝ) (c : ComplexSpace n) :
    contactComplexArgumentMap r (Fin.snoc c 0) = c := by
  ext j
  simp [contactComplexArgumentMap]

theorem contactComplexArgumentMap_real {n : ℕ} (r : Fin n → ℝ) (x : Space (n + 1))
    (hx : 0 < 1 + x (Fin.last n)) :
    contactComplexArgumentMap r (complexify x) = complexify (contactRealArgumentMap r x) := by
  ext j
  simp only [contactComplexArgumentMap, contactRealArgumentMap, complexify]
  have hlog : Complex.log (1 + (x (Fin.last n) : ℂ)) = (Real.log (1 + x (Fin.last n)) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hx.le]
  rw [hlog, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul,
    Real.rpow_def_of_pos hx]
  rw [mul_comm (r j)]

/-- The full contact field inherits the ORIGINAL analytic bound on its
actual independent open domain. No smallness tolerance is used to choose it.
Source: 09-subdivision.tex:115–145; 10-terminal.tex:64–80. -/
def contactAnalyticField {n : ℕ} (r : Fin n → ℝ) (g : BoundedAnalyticField n) :
    BoundedAnalyticField (n + 1) where
  domain := contactClockHalfPlane n ∩ (contactComplexArgumentMap r) ⁻¹' g.domain
  domain_open := (contactComplexArgumentMap_analytic r).continuousOn.isOpen_inter_preimage
    (contactClockHalfPlane_open n) g.domain_open
  value := fun z => g.value (contactComplexArgumentMap r z)
  analytic := fun z hz => (g.analytic _ hz.2).comp (contactComplexArgumentMap_analytic r z hz.1)
  bound := g.bound
  bound_positive := g.bound_positive
  bounded := fun z hz => g.bounded _ hz.2
  real_values := by
    intro x hx
    have hpositive : 0 < 1 + x (Fin.last n) := by
      have h := hx.1
      change -(1 / 2 : ℝ) < x (Fin.last n) at h
      linarith only [h]
    have hreal := contactComplexArgumentMap_real r x hpositive
    change (g.value (contactComplexArgumentMap r (complexify x))).im = 0
    rw [hreal]
    apply g.real_values
    change complexify (contactRealArgumentMap r x) ∈ g.domain
    rw [← hreal]
    exact hx.2

theorem contactAnalyticField_zero_section {n : ℕ} (r : Fin n → ℝ)
    (g : BoundedAnalyticField n) (c : ComplexSpace n) (hc : c ∈ g.domain) :
    Fin.snoc c 0 ∈ (contactAnalyticField r g).domain ∧
      (contactAnalyticField r g).value (Fin.snoc c 0) = g.value c := by
  constructor
  · constructor
    · simp only [contactClockHalfPlane, mem_setOf_eq, Fin.snoc_last, Complex.zero_re]
      norm_num
    · change contactComplexArgumentMap r (Fin.snoc c 0) ∈ g.domain
      rwa [contactComplexArgumentMap_zero]
  · change g.value (contactComplexArgumentMap r (Fin.snoc c 0)) = g.value c
    rw [contactComplexArgumentMap_zero]

theorem contactAnalyticField_real_value {n : ℕ} (r : Fin n → ℝ)
    (g : BoundedAnalyticField n) (x : Space (n + 1)) (hx : 0 < 1 + x (Fin.last n)) :
    (contactAnalyticField r g).realValue x = g.realValue (contactRealArgumentMap r x) := by
  change (g.value (contactComplexArgumentMap r (complexify x))).re = _
  rw [contactComplexArgumentMap_real r x hx]
  rfl

#print axioms contactComplexArgumentMap_analytic
#print axioms contactAnalyticField
#print axioms contactAnalyticField_zero_section
#print axioms contactAnalyticField_real_value

end Hilbert16.TerminalModels
