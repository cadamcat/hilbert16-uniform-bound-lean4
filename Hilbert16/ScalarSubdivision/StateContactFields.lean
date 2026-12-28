import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.CompactAnalyticFields
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.RealProfileNormalization
import Hilbert16.ScalarSubdivision.StateContactArguments
import Hilbert16.ScalarSubdivision.StateProfileArguments
/-! # Bounded contact fields around paired ordinary and state baselines -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {n : ℕ}

def stateContactDomain (E : BoundedAnalyticField (n + 1)) (r : Fin n → ℝ) :
    Set (ComplexSpace (n + 1 + 1)) :=
  {z | ‖stateContactParameter z‖ < 1 / 2 ∧ stateContactArgumentMap r z ∈ E.domain}

theorem stateContactDomain_open (E : BoundedAnalyticField (n + 1)) (r : Fin n → ℝ) :
    IsOpen (stateContactDomain E r) := by
  have hc : Continuous (stateContactParameter (n := n) : ComplexSpace (n + 1 + 1) → ℂ) :=
    continuous_iff_continuousAt.mpr (fun z => (stateContactParameter_analytic z).continuousAt)
  have hopen : IsOpen {z : ComplexSpace (n + 1 + 1) | ‖stateContactParameter z‖ < 1 / 2} :=
    isOpen_lt hc.norm continuous_const
  exact (show AnalyticOnNhd ℂ (stateContactArgumentMap r)
    {z | ‖stateContactParameter z‖ < 1 / 2} from
      fun z hz => stateContactArgumentMap_analytic r z hz).continuousOn.isOpen_inter_preimage
        hopen E.domain_open

def stateContactLeadingFunction (E : BoundedAnalyticField (n + 1)) (power : ℝ)
    (r : Fin n → ℝ) (z : ComplexSpace (n + 1 + 1)) : ℂ :=
  contactComplexPower (power - 1) (stateContactParameter z) * E.value (stateContactArgumentMap r z)

theorem stateContactLeadingFunction_analytic (E : BoundedAnalyticField (n + 1))
    (power : ℝ) (r : Fin n → ℝ) :
    AnalyticOnNhd ℂ (stateContactLeadingFunction E power r) (stateContactDomain E r) := by
  intro z hz
  exact ((contactComplexPower_analytic (power - 1) _
    (by simpa only [Metric.mem_ball, dist_zero_right] using hz.1)).comp
      (stateContactParameter_analytic z)).mul
    ((E.analytic _ hz.2).comp (stateContactArgumentMap_analytic r z hz.1))

theorem stateContactLeadingFunction_zero (E : BoundedAnalyticField (n + 1))
    (power : ℝ) (r : Fin n → ℝ) (y : ComplexSpace n) (s : ℂ) :
    stateContactLeadingFunction E power r (stateContactArguments y 0 s) =
      E.value (Fin.append y (fun _ : Fin 1 => s)) := by
  simp only [stateContactLeadingFunction, stateContactParameter_arguments,
    contactComplexPower_zero, stateContactArgumentMap_zero, one_mul]

/-- Compact paired ordinary-state baselines have one bounded analytic
contact field. Only the contact argument is set to zero; the state keeps
its full prescribed room. Source: 09-subdivision.tex:138–146,384–401. -/
theorem exists_stateContactLeadingField (E : BoundedAnalyticField (n + 1))
    (power : ℝ) (r : Fin n → ℝ) {S : Set (Space n × ℝ)} (hS : IsCompact S)
    (hSD : ∀ v ∈ S, complexify (Fin.append v.1 (fun _ : Fin 1 => v.2)) ∈ E.domain) :
    ∃ F : BoundedAnalyticField (n + 1 + 1),
      F.value = stateContactLeadingFunction E power r ∧ F.domain ⊆ stateContactDomain E r ∧
      ∀ v ∈ S, complexify (stateContactArguments v.1 0 v.2) ∈ F.domain := by
  let J : Space n × ℝ → Space (n + 1 + 1) := fun v => stateContactArguments v.1 0 v.2
  have hJ : Continuous J := zeroStateProfileArguments_continuous n 1
  have hbase (v : Space n × ℝ) (hv : v ∈ S) :
      complexify (J v) ∈ stateContactDomain E r := by
    refine ⟨?_, ?_⟩
    · rw [stateContactArguments_complexify, stateContactParameter_arguments]
      norm_num
    · rw [stateContactArguments_complexify, Complex.ofReal_zero, stateContactArgumentMap_zero]
      have hv' := hSD v hv
      rw [complexify_append] at hv'
      exact hv'
  have hreal (x : Space (n + 1 + 1)) (hx : complexify x ∈ stateContactDomain E r) :
      (stateContactLeadingFunction E power r (complexify x)).im = 0 := by
    have hw : |stateContactParameter x| < 1 / 2 := by
      simpa only [stateContactParameter, complexify, Complex.norm_real, Real.norm_eq_abs] using hx.1
    have hp : 0 ≤ 1 + stateContactParameter x := by linarith [neg_abs_le (stateContactParameter x)]
    have hmap := stateContactArgumentMap_complexify r x hp
    have hED : complexify (stateContactRealMap r x) ∈ E.domain := hmap ▸ hx.2
    have hpower : contactComplexPower (power - 1) (stateContactParameter (complexify x)) =
        (Real.rpow (1 + stateContactParameter x) (power - 1) : ℂ) :=
      contactComplexPower_real _ _ hp
    rw [stateContactLeadingFunction, hpower, hmap]
    have hi : (E.value (complexify (stateContactRealMap r x))).im = 0 := E.real_values _ hED
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [hi, mul_zero]
  obtain ⟨F, hF, hFD, hKF⟩ := exists_boundedAnalyticField_on_compact
    (stateContactDomain_open E r) _ (stateContactLeadingFunction_analytic E power r)
      hreal (hS.image hJ) (by rintro _ ⟨v, hv, rfl⟩; exact hbase v hv)
  exact ⟨F, hF, hFD, fun v hv => hKF _ ⟨v, hv, rfl⟩⟩

#print axioms stateContactLeadingFunction_analytic
#print axioms stateContactLeadingFunction_zero
#print axioms exists_stateContactLeadingField

end Hilbert16.ScalarSubdivision
