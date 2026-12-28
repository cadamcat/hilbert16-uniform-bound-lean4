import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.ContactArgumentMap
import Hilbert16.ScalarSubdivision.ContactComplexPowers
import Hilbert16.ScalarSubdivision.ProfileNormalization
import Hilbert16.ScalarSubdivision.RealProfileNormalization
/-! # Bounded normalized analytic fields after a contact-clock change -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {n m : ℕ}

def contactArgumentDomain (n m : ℕ) : Set (ComplexSpace (n + (1 + m))) :=
  {z | ‖contactArgument n m z‖ < 1 / 2}

theorem contactArgumentDomain_open (n m : ℕ) : IsOpen (contactArgumentDomain n m) := by
  have hc : Continuous (contactArgument n m : ComplexSpace (n + (1 + m)) → ℂ) :=
    continuous_iff_continuousAt.mpr (fun z => (contactArgument_analytic z).continuousAt)
  exact isOpen_lt hc.norm continuous_const

def contactFieldDomain (E : BoundedAnalyticField (n + m)) (r : Fin n → ℝ) (a : Fin m → ℝ) :
    Set (ComplexSpace (n + (1 + m))) :=
  {z | z ∈ contactArgumentDomain n m ∧ contactArgumentMap r a z ∈ E.domain}

theorem contactFieldDomain_open (E : BoundedAnalyticField (n + m))
    (r : Fin n → ℝ) (a : Fin m → ℝ) : IsOpen (contactFieldDomain E r a) := by
  have ha : AnalyticOnNhd ℂ (contactArgumentMap r a) (contactArgumentDomain n m) :=
    fun z hz => contactArgumentMap_analytic r a z hz
  exact ha.continuousOn.isOpen_inter_preimage (contactArgumentDomain_open n m) E.domain_open

def contactLeadingFunction (E : BoundedAnalyticField (n + m)) (power : ℝ)
    (r : Fin n → ℝ) (a : Fin m → ℝ) (z : ComplexSpace (n + (1 + m))) : ℂ :=
  contactComplexPower (power - 1) (contactArgument n m z) * E.value (contactArgumentMap r a z)

theorem contactLeadingFunction_analytic (E : BoundedAnalyticField (n + m))
    (power : ℝ) (r : Fin n → ℝ) (a : Fin m → ℝ) :
    AnalyticOnNhd ℂ (contactLeadingFunction E power r a) (contactFieldDomain E r a) := by
  intro z hz
  exact ((contactComplexPower_analytic (power - 1) _
    (by simpa only [Metric.mem_ball, dist_zero_right, contactArgumentDomain, mem_setOf_eq]
      using hz.1)).comp (contactArgument_analytic z)).mul
    ((E.analytic _ hz.2).comp (contactArgumentMap_analytic r a z hz.1))

theorem contactLeadingFunction_zero (E : BoundedAnalyticField (n + m))
    (power : ℝ) (r : Fin n → ℝ) (a : Fin m → ℝ) (B : ComplexSpace n) :
    contactLeadingFunction E power r a (Fin.append B (0 : ComplexSpace (1 + m))) =
      E.value (Fin.append B (0 : ComplexSpace m)) := by
  simp only [contactLeadingFunction, contactArgument, Fin.append_right, Pi.zero_apply,
    contactComplexPower_zero, contactArgumentMap_zero, one_mul]

theorem contactLeadingFunction_realPart (E : BoundedAnalyticField (n + m))
    (power : ℝ) (r : Fin n → ℝ) (a : Fin m → ℝ) (x : Space (n + (1 + m)))
    (hx : 0 ≤ 1 + contactArgument n m x) :
    (contactLeadingFunction E power r a (complexify x)).re =
      Real.rpow (1 + contactArgument n m x) (power - 1) *
        E.realValue (contactRealArgumentMap r a x) := by
  have hp : contactComplexPower (power - 1) (contactArgument n m (complexify x)) =
      (Real.rpow (1 + contactArgument n m x) (power - 1) : ℂ) :=
    contactComplexPower_real _ _ hx
  rw [contactLeadingFunction, hp, contactArgumentMap_complexify r a x hx]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Contact composition preserves the exact analytic field on a common
neighborhood of any compact admissible baseline family. The leading
contact-clock factor is retained. Source: 09-subdivision.tex:130–146. -/
theorem exists_contactLeadingField (E : BoundedAnalyticField (n + m))
    (power : ℝ) (r : Fin n → ℝ) (a : Fin m → ℝ) {S : Set (Space n)} (hS : IsCompact S)
    (hSD : ∀ y ∈ S, complexify (Fin.append y (0 : Space m)) ∈ E.domain) :
    ∃ F : BoundedAnalyticField (n + (1 + m)),
      F.value = contactLeadingFunction E power r a ∧
      F.domain ⊆ contactFieldDomain E r a ∧
      ∀ y ∈ S, complexify (Fin.append y (0 : Space (1 + m))) ∈ F.domain := by
  let J : Space n → ComplexSpace (n + (1 + m)) := fun y =>
    complexify (Fin.append y (0 : Space (1 + m)))
  have happend : Continuous (fun y : Space n => Fin.append y (0 : Space (1 + m))) :=
    (continuous_iff_continuousAt.mpr (fun z =>
      (appendPair_real_analytic n (1 + m) z).continuousAt)).comp (continuous_id.prodMk continuous_const)
  have hJ : Continuous J := (complexify_continuous _).comp happend
  have hJD : J '' S ⊆ contactFieldDomain E r a := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [J, contactArgumentDomain, mem_setOf_eq, contactArgument,
        complexify, Fin.append_right, Pi.zero_apply, Complex.ofReal_zero, norm_zero]
      norm_num
    · simp only [J, complexify_append, complexify_zero, contactArgumentMap_zero]
      simpa only [complexify_append, complexify_zero] using hSD y hy
  have ha := contactLeadingFunction_analytic E power r a
  obtain ⟨O, hSO, hO, hb⟩ :=
    Metric.exists_isOpen_isBounded_image_of_isCompact_of_forall_continuousAt (hS.image hJ)
      (fun z hz => (ha z (hJD hz)).continuousAt)
  obtain ⟨K, hK⟩ := hb.exists_norm_le
  refine ⟨{
    domain := O ∩ contactFieldDomain E r a
    domain_open := hO.inter (contactFieldDomain_open E r a)
    value := contactLeadingFunction E power r a
    analytic := fun z hz => ha z hz.2
    bound := max 1 K
    bound_positive := zero_lt_one.trans_le (le_max_left _ _)
    bounded := fun z hz => (hK _ ⟨z, hz.1, rfl⟩).trans (le_max_right _ _)
    real_values := ?_ }, rfl, fun _ hz => hz.2, fun y hy => ⟨hSO ⟨y, hy, rfl⟩, hJD ⟨y, hy, rfl⟩⟩⟩
  intro x hx
  change (contactLeadingFunction E power r a (complexify x)).im = 0
  have hy : |contactArgument n m x| < 1 / 2 := by
    simpa only [contactArgumentDomain, mem_setOf_eq, contactArgument, complexify,
      Complex.norm_real, Real.norm_eq_abs] using hx.2.1
  have hp : 0 ≤ 1 + contactArgument n m x := by linarith [neg_abs_le (contactArgument n m x)]
  have hmap := contactArgumentMap_complexify r a x hp
  have hED : complexify (contactRealArgumentMap r a x) ∈ E.domain := hmap ▸ hx.2.2
  have hpower : contactComplexPower (power - 1) (contactArgument n m (complexify x)) =
      (Real.rpow (1 + contactArgument n m x) (power - 1) : ℂ) :=
    contactComplexPower_real _ _ hp
  rw [contactLeadingFunction, hpower, hmap]
  have hi : (E.value (complexify (contactRealArgumentMap r a x))).im = 0 := E.real_values _ hED
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, hi, mul_zero, add_zero]

/-- Normalization on the complete compact baseline family is fixed
before the contact-profile tolerance. Source: 09-subdivision.tex:138–146,243–261. -/
theorem exists_normalizedContactField (E : BoundedAnalyticField (n + m))
    (power : ℝ) (r : Fin n → ℝ) (a : Fin m → ℝ) {S : Set (Space n)} (hS : IsCompact S)
    (hSD : ∀ y ∈ S, complexify (Fin.append y (0 : Space m)) ∈ E.domain)
    (hn : ∀ y ∈ S, E.value (complexify (Fin.append y (0 : Space m))) ≠ 0) :
    ∃ F G : BoundedAnalyticField (n + (1 + m)),
      F.value = contactLeadingFunction E power r a ∧ G.value = normalizedProfileValue F ∧
      ∀ y ∈ S, complexify (Fin.append y (0 : Space (1 + m))) ∈ F.domain ∧
        F.value (complexify (Fin.append y (0 : Space (1 + m)))) ≠ 0 ∧
        complexify (Fin.append y (0 : Space (1 + m))) ∈ G.domain := by
  obtain ⟨F, hF, _, hFD⟩ := exists_contactLeadingField E power r a hS hSD
  have hFn (y : Space n) (hy : y ∈ S) :
      F.value (complexify (Fin.append y (0 : Space (1 + m)))) ≠ 0 := by
    rw [hF, complexify_append, complexify_zero, contactLeadingFunction_zero]
    simpa only [complexify_append, complexify_zero] using hn y hy
  obtain ⟨G, hG, hGD, _⟩ := exists_normalizedField_on_zeroSlice F hS hFD hFn
  exact ⟨F, G, hF, hG, fun y hy => ⟨hFD y hy, hFn y hy, hGD y hy⟩⟩

#print axioms contactLeadingFunction_analytic
#print axioms contactLeadingFunction_zero
#print axioms contactLeadingFunction_realPart
#print axioms exists_contactLeadingField
#print axioms exists_normalizedContactField

end Hilbert16.ScalarSubdivision
