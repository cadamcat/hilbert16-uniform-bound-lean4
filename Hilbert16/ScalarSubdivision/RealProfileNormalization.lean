import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.AnalyticFieldProfiles
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
import Hilbert16.ScalarSubdivision.ProfileNormalization
/-! # Exact real amplitudes in normalization at zero profiles -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

theorem complexify_append {n r : ℕ} (y : Space n) (X : Space r) :
    complexify (Fin.append y X) = Fin.append (complexify y) (complexify X) := by
  ext k
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;>
    simp only [complexify, Fin.append_left, Fin.append_right]

theorem complexify_zero (n : ℕ) : complexify (0 : Space n) = 0 := by
  ext k
  simp only [complexify, Pi.zero_apply, Complex.ofReal_zero]

variable {n r : ℕ}

theorem normalizedField_zero (E G : BoundedAnalyticField (n + r))
    (hG : G.value = normalizedProfileValue E) (y : Space n) : fieldProfileValue G y 0 = 1 := by
  change (G.value (complexify (Fin.append y (0 : Space r)))).re = 1
  rw [hG, complexify_append, complexify_zero, normalizedProfileValue_zero]
  rfl

theorem zeroProfile_realValue_nonzero (E : BoundedAnalyticField (n + r))
    (y : Space n) (hy : complexify (Fin.append y (0 : Space r)) ∈ E.domain)
    (hn : E.value (complexify (Fin.append y (0 : Space r))) ≠ 0) :
    fieldProfileValue E y 0 ≠ 0 := by
  intro hzero
  apply hn
  apply Complex.ext
  · exact hzero
  · exact E.real_values _ hy

/-- The nonzero real value at zero profiles is retained exactly as an
ordinary-parameter amplitude. Source: 09-subdivision.tex:238–261. -/
theorem normalizedField_real_factorization (E G : BoundedAnalyticField (n + r))
    (hG : G.value = normalizedProfileValue E) (y : Space n) (X : Space r)
    (hz : complexify (Fin.append y X) ∈ profileNormalizationDomain E) :
    fieldProfileValue E y X = fieldProfileValue E y 0 * fieldProfileValue G y X := by
  have hbase : profileBase n r (complexify (Fin.append y X)) =
      complexify (Fin.append y (0 : Space r)) := by
    rw [complexify_append, profileBase_append, complexify_append, complexify_zero]
  have hreal : (E.value (profileBase n r (complexify (Fin.append y X)))).im = 0 := by
    rw [hbase]
    apply E.real_values
    change complexify (Fin.append y (0 : Space r)) ∈ E.domain
    rw [← hbase]
    exact hz.2.1
  have h := congrArg Complex.re
    (normalizedProfileValue_factorization E (complexify (Fin.append y X)) hz.2.2)
  rw [Complex.mul_re, hreal, zero_mul, sub_zero, hbase, ← hG] at h
  exact h

/-- A compact ordinary parameter family with a nonzero zero-profile
value has one normalized bounded analytic field on a neighborhood of the
entire zero slice. Source: 09-subdivision.tex:138–146,238–261. -/
theorem exists_normalizedField_on_zeroSlice (E : BoundedAnalyticField (n + r))
    {S : Set (Space n)} (hS : IsCompact S)
    (hSD : ∀ y ∈ S, complexify (Fin.append y (0 : Space r)) ∈ E.domain)
    (hn : ∀ y ∈ S, E.value (complexify (Fin.append y (0 : Space r))) ≠ 0) :
    ∃ G : BoundedAnalyticField (n + r), G.value = normalizedProfileValue E ∧
      (∀ y ∈ S, complexify (Fin.append y (0 : Space r)) ∈ G.domain) ∧
      G.domain ⊆ profileNormalizationDomain E := by
  let J : Space n → ComplexSpace (n + r) := fun y => complexify (Fin.append y (0 : Space r))
  have happend : Continuous (fun y : Space n => Fin.append y (0 : Space r)) :=
    (continuous_iff_continuousAt.mpr (fun q =>
      (appendPair_real_analytic n r q).continuousAt)).comp (continuous_id.prodMk continuous_const)
  have hJ : Continuous J := (complexify_continuous _).comp happend
  have hJD : J '' S ⊆ profileNormalizationDomain E := by
    rintro _ ⟨y, hy, rfl⟩
    have hbase : profileBase n r (J y) = J y := by
      dsimp only [J]
      rw [complexify_append, complexify_zero, profileBase_append]
    refine ⟨hSD y hy, ?_, ?_⟩
    · rw [hbase]
      exact hSD y hy
    · rw [hbase]
      exact hn y hy
  obtain ⟨G, hSG, hGD, hG⟩ := exists_normalizedProfileField E (hS.image hJ) hJD
  exact ⟨G, hG, fun y hy => hSG ⟨y, hy, rfl⟩, hGD⟩

#print axioms normalizedField_zero
#print axioms zeroProfile_realValue_nonzero
#print axioms normalizedField_real_factorization
#print axioms exists_normalizedField_on_zeroSlice

end Hilbert16.ScalarSubdivision
