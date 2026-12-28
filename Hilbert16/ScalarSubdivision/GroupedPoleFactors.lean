import Mathlib.Analysis.Analytic.Constructions
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.ScalarSubdivision.ComplexProductBounds
import Hilbert16.ScalarSubdivision.ConjugatePoleLabels
import Hilbert16.ScalarSubdivision.ConjugatePoleMultisets
import Hilbert16.ScalarSubdivision.PoleExtraction
import Hilbert16.ScalarSubdivision.PoleSignPatterns
import Hilbert16.ScalarSubdivision.ReciprocalCorrections
/-! # Exact real formulas for grouped pole corrections -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem conjugate_reciprocal_pair (w : ℂ) :
    (1 - w)⁻¹ * (1 - (starRingEnd ℂ) w)⁻¹ =
      ((((1 - w.re) ^ 2 + w.im ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hden : (1 - w) * (1 - (starRingEnd ℂ) w) =
      (((1 - w.re) ^ 2 + w.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im] <;> ring
  rw [← mul_inv, hden, Complex.ofReal_inv]

theorem conjugation_equivariant_im_zero (t : ℂ → ℂ)
    (ht : ∀ z, t ((starRingEnd ℂ) z) = (starRingEnd ℂ) (t z))
    (z : ℂ) (hz : z.im = 0) : (t z).im = 0 := by
  have hconj : (starRingEnd ℂ) z = z := by apply Complex.ext <;> simp [hz]
  have h := congrArg Complex.im (ht z)
  rw [hconj] at h
  change (t z).im = -(t z).im at h
  linarith

theorem FixedPoleHalfplanes.reciprocal_formula {α : Type} {q : ℕ} {B : Set α}
    {poles : Fin q → α → ℂ} (G : FixedPoleHalfplanes B poles) (p : α) (hp : p ∈ B)
    (hs : (poleTupleMultiset (fun k => poles k p)).map (starRingEnd ℂ) =
      poleTupleMultiset (fun k => poles k p)) (t : ℂ → ℂ)
    (ht : ∀ z, t ((starRingEnd ℂ) z) = (starRingEnd ℂ) (t z)) :
    (∏ k, (1 - t (poles k p))⁻¹) =
      (((∏ k ∈ G.realIndices, (1 - (t (poles k p)).re)⁻¹) *
        (∏ k ∈ G.upperIndices, ((1 - (t (poles k p)).re) ^ 2 +
          (t (poles k p)).im ^ 2)⁻¹) : ℝ) : ℂ) := by
  rw [G.product_grouping p hp hs (fun z => (1 - t z)⁻¹)]
  have hR : (∏ k ∈ G.realIndices, (1 - t (poles k p))⁻¹) =
      ((∏ k ∈ G.realIndices, (1 - (t (poles k p)).re)⁻¹ : ℝ) : ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro k hk
    have him := conjugation_equivariant_im_zero t ht (poles k p) ((G.real_iff p hp k).mp hk)
    have heq : t (poles k p) = ((t (poles k p)).re : ℂ) := by apply Complex.ext <;> simp [him]
    rw [heq]
    simp
  have hU : (∏ k ∈ G.upperIndices,
        ((1 - t (poles k p))⁻¹ * (1 - t ((starRingEnd ℂ) (poles k p)))⁻¹)) =
      ((∏ k ∈ G.upperIndices,
        ((1 - (t (poles k p)).re) ^ 2 + (t (poles k p)).im ^ 2)⁻¹ : ℝ) : ℂ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro k _
    rw [ht]
    simpa only [Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_pow, Complex.ofReal_one] using conjugate_reciprocal_pair (t (poles k p))
  rw [hR, hU, Complex.ofReal_mul]

def signedPoleTranslation (c σ : ℝ) (z : ℂ) : ℂ := (σ : ℂ) * (z - (c : ℂ))

theorem signedPoleTranslation_conjugate (c σ : ℝ) (z : ℂ) :
    signedPoleTranslation c σ ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (signedPoleTranslation c σ z) := by
  simp [signedPoleTranslation]

def translatedCanonicalPoleRatio (c σ u : ℝ) (z : ℂ) : ℂ :=
  poleRatio (signedPoleTranslation c σ z) (canonicalPoleLabel (signedPoleTranslation c σ z) u) (u : ℂ)

theorem translatedCanonicalPoleRatio_conjugate (c σ u : ℝ) (z : ℂ) :
    translatedCanonicalPoleRatio c σ u ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (translatedCanonicalPoleRatio c σ u z) := by
  simp only [translatedCanonicalPoleRatio, signedPoleTranslation_conjugate,
    canonicalPoleLabel_conjugate, poleRatio_conjugate]

/-- On the actual far piece, every conjugate pair contributes a real
quadratic reciprocal and every real pole a real linear reciprocal.
The selected finite index sets are fixed on the entire base.
Source: 09-subdivision.tex:223–254. -/
theorem FixedPoleHalfplanes.far_reciprocal_formula {α : Type} {q : ℕ} {B : Set α}
    {poles : Fin q → α → ℂ} (G : FixedPoleHalfplanes B poles) (p : α) (hp : p ∈ B)
    (hs : (poleTupleMultiset (fun k => poles k p)).map (starRingEnd ℂ) =
      poleTupleMultiset (fun k => poles k p)) (c σ : ℝ) (large : Fin q → Bool)
    {u δ : ℝ} (hu : 0 < u) (hδ : δ < 1)
    (hnonzero : ∀ k, large k = false → signedPoleTranslation c σ (poles k p) ≠ 0)
    (hratio : ∀ k, ‖poleRatio (signedPoleTranslation c σ (poles k p)) (large k) (u : ℂ)‖ < δ) :
    let R := fun k => poleRatio (signedPoleTranslation c σ (poles k p)) (large k) (u : ℂ)
    poleReciprocalUnit (fun k => signedPoleTranslation c σ (poles k p)) large (u : ℂ) =
      (((∏ k ∈ G.realIndices, (1 - (R k).re)⁻¹) *
        (∏ k ∈ G.upperIndices, ((1 - (R k).re) ^ 2 + (R k).im ^ 2)⁻¹) : ℝ) : ℂ) := by
  have h := G.reciprocal_formula p hp hs (translatedCanonicalPoleRatio c σ u)
    (translatedCanonicalPoleRatio_conjugate c σ u)
  have hlabel (k : Fin q) := small_poleRatio_label_canonical
    (signedPoleTranslation c σ (poles k p)) (large k) hu hδ (hnonzero k) (hratio k)
  simp only [translatedCanonicalPoleRatio] at h
  simp_rw [← hlabel] at h
  exact h

#print axioms conjugate_reciprocal_pair
#print axioms FixedPoleHalfplanes.far_reciprocal_formula

end Hilbert16.ScalarSubdivision
