import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalModels.ContactAnalyticFields
import Hilbert16.TerminalModels.ContactClockPowers
/-! # Independent bounded analytic fields for the contact Euler clock -/

noncomputable section

namespace Hilbert16.TerminalModels

open Hilbert16.Blueprint Set Metric

/-- The Euler multiplier is included in the independent analytic field.
Its complex clock room and bound depend on the old exponent, before any
later profile tolerance is requested. -/
def contactEulerField {n : ℕ} (q : ℝ) (r : Fin n → ℝ) (g : BoundedAnalyticField n) :
    BoundedAnalyticField (n + 1) where
  domain := (contactAnalyticField r g).domain ∩
    {z | z (Fin.last n) ∈ ball (0 : ℂ) (contactPowerRoom q)}
  domain_open := by
    apply (contactAnalyticField r g).domain_open.inter
    exact (isOpen_ball : IsOpen (ball (0 : ℂ) (contactPowerRoom q))).preimage
      (continuous_apply (Fin.last n))
  value := fun z => contactComplexPower q (z (Fin.last n)) * (contactAnalyticField r g).value z
  analytic := by
    intro z hz
    have hpositive : 0 < (1 + z (Fin.last n)).re := by
      have h := hz.1.1
      change -(1 / 2 : ℝ) < (z (Fin.last n)).re at h
      change 0 < 1 + (z (Fin.last n)).re
      linarith only [h]
    have hfactor : AnalyticAt ℂ
        (fun w : ComplexSpace (n + 1) => contactComplexPower q (w (Fin.last n))) z :=
      AnalyticAt.comp (g := contactComplexPower q) (f := fun w : ComplexSpace (n + 1) => w (Fin.last n))
        (contactComplexPower_analytic q hpositive)
        ((ContinuousLinearMap.proj (Fin.last n) : ComplexSpace (n + 1) →L[ℂ] ℂ).analyticAt z)
    exact hfactor.mul ((contactAnalyticField r g).analytic z hz.1)
  bound := 2 * g.bound
  bound_positive := mul_pos (by norm_num) g.bound_positive
  bounded := by
    intro z hz
    rw [norm_mul]
    exact mul_le_mul ((contactPowerRoom_spec q).2.2 _ hz.2).le
      ((contactAnalyticField r g).bounded _ hz.1) (norm_nonneg _) (by norm_num)
  real_values := by
    intro x hx
    have hpositive : 0 < 1 + x (Fin.last n) := by
      have h := hx.1.1
      change -(1 / 2 : ℝ) < x (Fin.last n) at h
      linarith only [h]
    have hreal := (contactAnalyticField r g).real_values x hx.1
    change (contactComplexPower q (x (Fin.last n) : ℂ) *
      (contactAnalyticField r g).value (fun j => (x j : ℂ))).im = 0
    rw [contactComplexPower_real q _ hpositive]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      hreal, mul_zero, zero_mul, add_zero]

theorem contactEulerField_real_value {n : ℕ} (q : ℝ) (r : Fin n → ℝ)
    (g : BoundedAnalyticField n) (x : Space (n + 1)) (hx : 0 < 1 + x (Fin.last n)) :
    (contactEulerField q r g).realValue x =
      (1 + x (Fin.last n)) ^ q * g.realValue (contactRealArgumentMap r x) := by
  change (contactComplexPower q (x (Fin.last n) : ℂ) *
    (contactAnalyticField r g).value (complexify x)).re = _
  rw [contactComplexPower_real q _ hx]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact congrArg (fun v => (1 + x (Fin.last n)) ^ q * v)
    (contactAnalyticField_real_value r g x hx)

theorem contactEulerField_zero_section {n : ℕ} (q : ℝ) (r : Fin n → ℝ)
    (g : BoundedAnalyticField n) (c : ComplexSpace n) (hc : c ∈ g.domain) :
    Fin.snoc c 0 ∈ (contactEulerField q r g).domain ∧
      (contactEulerField q r g).value (Fin.snoc c 0) = g.value c := by
  obtain ⟨hdom, hval⟩ := contactAnalyticField_zero_section r g c hc
  constructor
  · refine ⟨hdom, ?_⟩
    simpa only [Set.mem_ofPred_eq, Fin.snoc_last] using
      (mem_ball_self (contactPowerRoom_spec q).1 : (0 : ℂ) ∈ ball 0 (contactPowerRoom q))
  · change contactComplexPower q ((Fin.snoc c (0 : ℂ) : ComplexSpace (n + 1)) (Fin.last n)) *
      (contactAnalyticField r g).value (Fin.snoc c 0) = g.value c
    rw [Fin.snoc_last, contactComplexPower_zero, one_mul, hval]

/-- The SAME bounded independent field gives the exact contact scalar
identity for arbitrary independent baseline coefficients, including zeros.
There is no trajectory, endpoint match or limiting request in this identity.
Source: 09-subdivision.tex:115–145. -/
theorem contact_euler_source_identity {n : ℕ} (A lam baseline t : ℝ)
    (r b : Fin n → ℝ) (g : BoundedAnalyticField n)
    (hbase : 0 < baseline) (ht : 0 < t) :
    t / (baseline + t) * A * (baseline + t) ^ lam *
      g.realValue (fun j => b j * (baseline + t) ^ r j) =
    (A * baseline ^ (lam - 1)) * t *
      (contactEulerField (lam - 1) r g).realValue
        (Fin.snoc (fun j => b j * baseline ^ r j) (t / baseline)) := by
  have hpositive : 0 < 1 + t / baseline := by positivity
  have hinput : contactRealArgumentMap r
      (Fin.snoc (fun j => b j * baseline ^ r j) (t / baseline)) =
        (fun j => b j * (baseline + t) ^ r j) := by
    ext j
    simp only [contactRealArgumentMap, Fin.snoc_castSucc, Fin.snoc_last]
    exact (contact_profile_power_identity (b j) (r j) baseline t hbase ht).symm
  rw [contactEulerField_real_value _ _ _ _ (by simpa only [Fin.snoc_last] using hpositive),
    Fin.snoc_last, hinput, contact_euler_power_identity A lam baseline t hbase ht]
  ring

#print axioms contactEulerField
#print axioms contactEulerField_zero_section
#print axioms contact_euler_source_identity

end Hilbert16.TerminalModels
