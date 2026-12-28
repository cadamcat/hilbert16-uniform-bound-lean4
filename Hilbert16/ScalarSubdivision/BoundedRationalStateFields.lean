import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.ContactAnalyticField
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Joint bounded analytic fields for finite rational coefficient data -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def rationalStateNumerator (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) : ℂ :=
  ∑ k : Fin (M + 1), x (Fin.castAdd 1 (Fin.castAdd (q + 1) k)) *
    x (Fin.natAdd ((M + 1) + (q + 1)) (0 : Fin 1)) ^ k.val

def rationalStateDenominator (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) : ℂ :=
  ∑ k : Fin (q + 1), x (Fin.castAdd 1 (Fin.natAdd (M + 1) k)) *
    x (Fin.natAdd ((M + 1) + (q + 1)) (0 : Fin 1)) ^ k.val

def rationalStateFunction (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) : ℂ :=
  rationalStateNumerator M q x / rationalStateDenominator M q x

def rationalStateDomain (M q : ℕ) : Set (ComplexSpace ((M + 1) + (q + 1) + 1)) :=
  {x | rationalStateDenominator M q x ≠ 0}

theorem rationalStateNumerator_analytic (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) :
    AnalyticAt ℂ (rationalStateNumerator M q) x := by
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt x).mul
    (((ContinuousLinearMap.proj (R := ℂ) _).analyticAt x).pow k.val)

theorem rationalStateDenominator_analytic (M q : ℕ) (x : ComplexSpace ((M + 1) + (q + 1) + 1)) :
    AnalyticAt ℂ (rationalStateDenominator M q) x := by
  apply Finset.analyticAt_fun_sum
  intro k _
  exact ((ContinuousLinearMap.proj (R := ℂ) _).analyticAt x).mul
    (((ContinuousLinearMap.proj (R := ℂ) _).analyticAt x).pow k.val)

theorem rationalStateDomain_open (M q : ℕ) : IsOpen (rationalStateDomain M q) :=
  isOpen_ne_fun (continuous_iff_continuousAt.mpr (fun x => (rationalStateDenominator_analytic M q x).continuousAt))
    continuous_const

theorem rationalStateFunction_analytic (M q : ℕ) :
    AnalyticOnNhd ℂ (rationalStateFunction M q) (rationalStateDomain M q) := by
  intro x hx
  exact (rationalStateNumerator_analytic M q x).div (rationalStateDenominator_analytic M q x) hx

theorem rationalStateNumerator_complexify (M q : ℕ) (x : Space ((M + 1) + (q + 1) + 1)) :
    rationalStateNumerator M q (complexify x) =
      ((∑ k : Fin (M + 1), x (Fin.castAdd 1 (Fin.castAdd (q + 1) k)) *
        x (Fin.natAdd ((M + 1) + (q + 1)) (0 : Fin 1)) ^ k.val : ℝ) : ℂ) := by
  simp only [rationalStateNumerator, complexify, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow]

theorem rationalStateDenominator_complexify (M q : ℕ) (x : Space ((M + 1) + (q + 1) + 1)) :
    rationalStateDenominator M q (complexify x) =
      ((∑ k : Fin (q + 1), x (Fin.castAdd 1 (Fin.natAdd (M + 1) k)) *
        x (Fin.natAdd ((M + 1) + (q + 1)) (0 : Fin 1)) ^ k.val : ℝ) : ℂ) := by
  simp only [rationalStateDenominator, complexify, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_pow]

theorem rationalStateFunction_real (M q : ℕ) (x : Space ((M + 1) + (q + 1) + 1)) :
    (rationalStateFunction M q (complexify x)).im = 0 := by
  rw [rationalStateFunction, rationalStateNumerator_complexify, rationalStateDenominator_complexify,
    ← Complex.ofReal_div]
  rfl

theorem rationalStateFunction_arguments (M q : ℕ) (c : Space (M + 1)) (b : Space (q + 1)) (z : ℝ) :
    rationalStateFunction M q (complexify (stateProfileArguments c b z)) =
      (((∑ k : Fin (M + 1), c k * z ^ k.val) /
        (∑ k : Fin (q + 1), b k * z ^ k.val) : ℝ) : ℂ) := by
  rw [rationalStateFunction, rationalStateNumerator_complexify, rationalStateDenominator_complexify,
    ← Complex.ofReal_div]
  simp only [stateProfileArguments, Fin.append_left, Fin.append_right]

/-- A compact regular coefficient-state family has one joint bounded
analytic rational field on an open complex neighborhood of the whole
family. Source: 09-subdivision.tex:384–401,433–450. -/
theorem exists_boundedRationalStateField (M q : ℕ)
    {K : Set (Space ((M + 1) + (q + 1) + 1))} (hK : IsCompact K)
    (hregular : ∀ x ∈ K, rationalStateDenominator M q (complexify x) ≠ 0) :
    ∃ E : BoundedAnalyticField ((M + 1) + (q + 1) + 1),
      E.value = rationalStateFunction M q ∧ E.domain ⊆ rationalStateDomain M q ∧
        ∀ x ∈ K, complexify x ∈ E.domain := by
  have hC := hK.image (complexify_continuous _)
  have hCD : complexify '' K ⊆ rationalStateDomain M q := by
    rintro _ ⟨x, hx, rfl⟩
    exact hregular x hx
  obtain ⟨O, hCO, hO, hb⟩ :=
    Metric.exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt hC
      (fun x hx => (rationalStateFunction_analytic M q x (hCD hx)).continuousAt)
  obtain ⟨L, hL⟩ := hb.exists_norm_le
  refine ⟨{
    domain := O ∩ rationalStateDomain M q
    domain_open := hO.inter (rationalStateDomain_open M q)
    value := rationalStateFunction M q
    analytic := fun x hx => rationalStateFunction_analytic M q x hx.2
    bound := max 1 L
    bound_positive := zero_lt_one.trans_le (le_max_left _ _)
    bounded := fun x hx => (hL _ ⟨x, hx.1, rfl⟩).trans (le_max_right _ _)
    real_values := fun x _ => rationalStateFunction_real M q x },
    rfl, fun _ hx => hx.2, fun x hx => ⟨hCO ⟨x, hx, rfl⟩, hregular x hx⟩⟩

#print axioms rationalStateFunction_analytic
#print axioms rationalStateFunction_arguments
#print axioms exists_boundedRationalStateField

end Hilbert16.ScalarSubdivision
