import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
/-! # Normalization at zero profiles on a common analytic neighborhood -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Filter Hilbert16.Blueprint
open scoped Topology

def profileBase (n r : ℕ) (z : ComplexSpace (n + r)) : ComplexSpace (n + r) :=
  Fin.append (fun k => z (Fin.castAdd r k)) 0

theorem profileBase_analytic (n r : ℕ) (z : ComplexSpace (n + r)) :
    AnalyticAt ℂ (profileBase n r) z := by
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · simp only [profileBase, Fin.append_left]
    exact (ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd r k)).analyticAt z
  · simp only [profileBase, Fin.append_right, Pi.zero_apply]
    exact analyticAt_const

theorem profileBase_continuous (n r : ℕ) : Continuous (profileBase n r) :=
  continuous_iff_continuousAt.mpr (fun z => (profileBase_analytic n r z).continuousAt)

theorem profileBase_append (n r : ℕ) (y : ComplexSpace n) (X : ComplexSpace r) :
    profileBase n r (Fin.append y X) = Fin.append y 0 := by
  ext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
    simp only [profileBase, Fin.append_left, Fin.append_right]

variable {n r : ℕ}

def normalizedProfileValue (E : BoundedAnalyticField (n + r)) (z : ComplexSpace (n + r)) : ℂ :=
  if E.value (profileBase n r z) = 0 then 1 else E.value z / E.value (profileBase n r z)

def profileNormalizationDomain (E : BoundedAnalyticField (n + r)) : Set (ComplexSpace (n + r)) :=
  {z | z ∈ E.domain ∧ profileBase n r z ∈ E.domain ∧ E.value (profileBase n r z) ≠ 0}

theorem profileNormalizationDomain_open (E : BoundedAnalyticField (n + r)) :
    IsOpen (profileNormalizationDomain E) := by
  have hnonzero : IsOpen {z | z ∈ E.domain ∧ E.value z ≠ 0} := by
    simpa only [inter_def, mem_preimage, mem_compl_iff, mem_singleton_iff] using
      E.analytic.continuousOn.isOpen_inter_preimage E.domain_open
        (isOpen_compl_singleton (x := (0 : ℂ)))
  exact E.domain_open.inter (hnonzero.preimage (profileBase_continuous n r))

theorem normalizedProfileValue_zero (E : BoundedAnalyticField (n + r)) (y : ComplexSpace n) :
    normalizedProfileValue E (Fin.append y (0 : ComplexSpace r)) = 1 := by
  unfold normalizedProfileValue
  rw [profileBase_append]
  split_ifs with h
  · rfl
  · exact div_self h

theorem normalizedProfileValue_analytic (E : BoundedAnalyticField (n + r)) :
    AnalyticOnNhd ℂ (normalizedProfileValue E) (profileNormalizationDomain E) := by
  intro z hz
  have hdenom := (E.analytic _ hz.2.1).comp (profileBase_analytic n r z)
  apply ((E.analytic z hz.1).div hdenom hz.2.2).congr
  filter_upwards [hdenom.continuousAt.eventually_ne hz.2.2] with w hw
  change E.value (profileBase n r w) ≠ 0 at hw
  change E.value w / E.value (profileBase n r w) = normalizedProfileValue E w
  simp only [normalizedProfileValue, hw, ↓reduceIte]

theorem normalizedProfileValue_real (E : BoundedAnalyticField (n + r))
    (x : Space (n + r)) (hx : complexify x ∈ profileNormalizationDomain E) :
    (normalizedProfileValue E (complexify x)).im = 0 := by
  have hbase : profileBase n r (complexify x) =
      complexify (Fin.append (fun k => x (Fin.castAdd r k)) (0 : Space r)) := by
    ext k
    refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
      simp only [profileBase, complexify, Fin.append_left, Fin.append_right,
        Pi.zero_apply, Complex.ofReal_zero]
  have hreal : (E.value (complexify x)).im = 0 := E.real_values x hx.1
  have hdenom : (E.value (profileBase n r (complexify x))).im = 0 := by
    rw [hbase]
    apply E.real_values
    change complexify (Fin.append (fun k => x (Fin.castAdd r k)) (0 : Space r)) ∈ E.domain
    rw [← hbase]
    exact hx.2.1
  simp only [normalizedProfileValue, hx.2.2, ↓reduceIte, Complex.div_im, hreal, hdenom,
    zero_mul, mul_zero, sub_zero, zero_div]

theorem normalizedProfileValue_factorization (E : BoundedAnalyticField (n + r))
    (z : ComplexSpace (n + r)) (hz : E.value (profileBase n r z) ≠ 0) :
    E.value z = E.value (profileBase n r z) * normalizedProfileValue E z := by
  rw [normalizedProfileValue, if_neg hz, mul_div_cancel₀ _ hz]

/-- Normalization by the nonzero value at zero profiles retains one
bounded analytic field around any compact set of admissible arguments.
Its value at zero profiles is one even outside that local domain.
Source: 09-subdivision.tex:238–261. -/
theorem exists_normalizedProfileField (E : BoundedAnalyticField (n + r))
    {S : Set (ComplexSpace (n + r))} (hS : IsCompact S)
    (hSD : S ⊆ profileNormalizationDomain E) :
    ∃ F : BoundedAnalyticField (n + r), S ⊆ F.domain ∧
      F.domain ⊆ profileNormalizationDomain E ∧ F.value = normalizedProfileValue E := by
  let U : Fin 1 → ComplexSpace (n + r) → ℂ := fun _ z => E.value (profileBase n r z)
  have ha (i : Fin 1) : AnalyticOnNhd ℂ (U i) (profileNormalizationDomain E) :=
    fun z hz => (E.analytic _ hz.2.1).comp (profileBase_analytic n r z)
  obtain ⟨D, hD, hSD', hDD, K, hK, hb⟩ := finite_complex_units_bounded hS hSD
    (profileNormalizationDomain_open E) U ha (fun _ z hz => hz.2.2)
  refine ⟨{
    domain := D
    domain_open := hD
    value := normalizedProfileValue E
    analytic := (normalizedProfileValue_analytic E).mono hDD
    bound := E.bound * K
    bound_positive := mul_pos E.bound_positive (zero_lt_one.trans_le hK)
    bounded := ?_
    real_values := fun x hx => normalizedProfileValue_real E x (hDD hx) }, hSD', hDD, rfl⟩
  intro z hz
  rw [normalizedProfileValue, if_neg (hDD hz).2.2, div_eq_mul_inv, norm_mul]
  exact mul_le_mul (E.bounded z (hDD hz).1) (hb 0 z hz).2 (norm_nonneg _)
    E.bound_positive.le

#print axioms normalizedProfileValue_zero
#print axioms normalizedProfileValue_analytic
#print axioms normalizedProfileValue_factorization
#print axioms exists_normalizedProfileField

end Hilbert16.ScalarSubdivision
