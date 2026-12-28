import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.ScalarSubdivision.DefinableBoxScales
import Hilbert16.ScalarSubdivision.ReflectedScalarJets
import Hilbert16.ScalarSubdivision.ReflectedUniformBoxes
import Hilbert16.ScalarSubdivision.ScalarCoordinateDomains
import Hilbert16.ScalarSubdivision.ScalarJetBounds
import Hilbert16.ScalarSubdivision.StateReflection
/-! # Equality of the actual definable box scales under reflection -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

theorem scalarJetFiber_image_reflection (P : ScalarIdentityPiece A) (k : ℕ)
    (q : Space (a + 1)) :
    ((fun t => scalarJetSum (stateReflectionPiece P) k (Fin.snoc q t)) ''
      {t : ℝ | Fin.snoc q t ∈ scalarCoordinateDomain (stateReflectionPiece P)}) =
    ((fun t => scalarJetSum P k (Fin.snoc q t)) ''
      {t : ℝ | Fin.snoc q t ∈ scalarCoordinateDomain P}) := by
  ext v
  constructor
  · rintro ⟨t, ht, hv⟩
    exact ⟨-t, (scalarCoordinateDomain_reflection P q t).mp ht,
      (scalarJetSum_reflection P k q t).symm.trans hv⟩
  · rintro ⟨t, ht, hv⟩
    refine ⟨-t, (scalarCoordinateDomain_reflection P q (-t)).mpr ?_, ?_⟩
    · simpa only [mem_setOf_eq, neg_neg] using ht
    · simpa only [scalarJetSum_reflection, neg_neg] using hv

/-- The actual definable scale, not just its comparison class, is
unchanged by reflection. Source: 09-subdivision.tex:355–363,403–419. -/
theorem scalarBoxScale_reflection (P : ScalarIdentityPiece A) (B : UniformBoxForm P)
    (p : Space a) (τ : ℝ) :
    scalarBoxScale (stateReflectionPiece P) (stateReflectionBox B) p τ =
      scalarBoxScale P B p τ := by
  change sSup ((fun t => scalarJetSum (stateReflectionPiece P) B.order (Fin.snoc (Fin.snoc p τ) t)) ''
    {t : ℝ | Fin.snoc (Fin.snoc p τ) t ∈ scalarCoordinateDomain (stateReflectionPiece P)}) /
      boxJetSumConstant B = _
  rw [scalarJetFiber_image_reflection]
  rfl

#print axioms scalarJetFiber_image_reflection
#print axioms scalarBoxScale_reflection

end Hilbert16.ScalarSubdivision
