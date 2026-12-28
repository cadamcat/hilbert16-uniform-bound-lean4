import Hilbert16.ScalarSubdivision.ConjugateGrouping
import Hilbert16.ScalarSubdivision.ConjugatePoleMultisets
import Hilbert16.ScalarSubdivision.PoleCorrectionBounds
import Hilbert16.ScalarSubdivision.PoleExtraction
/-! # Conjugation-compatible extraction labels for far poles -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

theorem small_poleRatio_label_iff (pole : ℂ) (large : Bool) {u δ : ℝ}
    (hu : 0 < u) (hδ : δ < 1) (hp : large = false → pole ≠ 0)
    (hratio : ‖poleRatio pole large (u : ℂ)‖ < δ) :
    large = true ↔ ‖pole‖ < u := by
  rw [norm_poleRatio_real pole large hu] at hratio
  cases large with
  | false =>
    have hpu : u < ‖pole‖ := (div_lt_one (norm_pos_iff.mpr (hp rfl))).mp (hratio.trans hδ)
    simp only [Bool.false_eq_true, false_iff]
    exact not_lt.mpr hpu.le
  | true =>
    have hpu : ‖pole‖ < u := (div_lt_one hu).mp (hratio.trans hδ)
    exact ⟨fun _ => hpu, fun _ => rfl⟩

def canonicalPoleLabel (pole : ℂ) (u : ℝ) : Bool := decide (‖pole‖ < u)

theorem small_poleRatio_label_canonical (pole : ℂ) (large : Bool) {u δ : ℝ}
    (hu : 0 < u) (hδ : δ < 1) (hp : large = false → pole ≠ 0)
    (hratio : ‖poleRatio pole large (u : ℂ)‖ < δ) : large = canonicalPoleLabel pole u := by
  have hiff := small_poleRatio_label_iff pole large hu hδ hp hratio
  by_cases h : ‖pole‖ < u
  · simp only [canonicalPoleLabel, h, decide_true]
    exact hiff.mpr h
  · have hlarge : large = false := by
      cases hb : large
      · rfl
      · exact False.elim (h (hiff.mp hb))
    simp [canonicalPoleLabel, h, hlarge]

theorem canonicalPoleLabel_conjugate (pole : ℂ) (u : ℝ) :
    canonicalPoleLabel ((starRingEnd ℂ) pole) u = canonicalPoleLabel pole u := by
  simp [canonicalPoleLabel]

theorem poleBaseFactor_conjugate (pole : ℂ) (large : Bool) :
    poleBaseFactor ((starRingEnd ℂ) pole) large = (starRingEnd ℂ) (poleBaseFactor pole large) := by
  cases large <;> simp [poleBaseFactor]

theorem poleRatio_conjugate (pole : ℂ) (large : Bool) (u : ℝ) :
    poleRatio ((starRingEnd ℂ) pole) large (u : ℂ) =
      (starRingEnd ℂ) (poleRatio pole large (u : ℂ)) := by
  cases large <;> simp [poleRatio]

theorem conjugate_multiset_map (s : Multiset ℂ)
    (hs : s.map (starRingEnd ℂ) = s) (f : ℂ → ℂ)
    (hf : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) :
    (s.map f).map (starRingEnd ℂ) = s.map f := by
  simp only [Multiset.map_map, Function.comp_def]
  simp_rw [← hf]
  change s.map (f ∘ (starRingEnd ℂ)) = s.map f
  rw [← Multiset.map_map, hs]

/-- Small far ratios force conjugate poles to have the same extraction
choice. The base prefactor therefore remains real.
Source: 09-subdivision.tex:223–233. -/
theorem poleAmplitude_real {q : ℕ} (poles : Fin q → ℂ) (large : Fin q → Bool)
    (hs : (poleTupleMultiset poles).map (starRingEnd ℂ) = poleTupleMultiset poles)
    {u δ : ℝ} (hu : 0 < u) (hδ : δ < 1)
    (hp : ∀ k, large k = false → poles k ≠ 0)
    (hratio : ∀ k, ‖poleRatio (poles k) (large k) (u : ℂ)‖ < δ) :
    (poleAmplitude poles large).im = 0 := by
  let f := fun z => poleBaseFactor z (canonicalPoleLabel z u)
  have hf (z : ℂ) : f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z) := by
    dsimp only [f]
    rw [canonicalPoleLabel_conjugate, poleBaseFactor_conjugate]
  have hreal := conjugate_multiset_product_real (poleTupleMultiset poles) hs f hf
  have heq : poleAmplitude poles large = ((poleTupleMultiset poles).map f).prod := by
    simp only [poleTupleMultiset, Multiset.map_map, Function.comp_def]
    change (∏ k, poleBaseFactor (poles k) (large k)) = ∏ k, f (poles k)
    apply Finset.prod_congr rfl
    intro k _
    rw [small_poleRatio_label_canonical (poles k) (large k) hu hδ (hp k) (hratio k)]
  rw [heq]
  exact hreal

theorem poleReciprocalUnit_real {q : ℕ} (poles : Fin q → ℂ) (large : Fin q → Bool)
    (hs : (poleTupleMultiset poles).map (starRingEnd ℂ) = poleTupleMultiset poles)
    {u δ : ℝ} (hu : 0 < u) (hδ : δ < 1)
    (hp : ∀ k, large k = false → poles k ≠ 0)
    (hratio : ∀ k, ‖poleRatio (poles k) (large k) (u : ℂ)‖ < δ) :
    (poleReciprocalUnit poles large (u : ℂ)).im = 0 := by
  let f := fun z => (1 - poleRatio z (canonicalPoleLabel z u) (u : ℂ))⁻¹
  have hf (z : ℂ) : f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z) := by
    dsimp only [f]
    rw [canonicalPoleLabel_conjugate, poleRatio_conjugate]
    simp
  have hreal := conjugate_multiset_product_real (poleTupleMultiset poles) hs f hf
  have heq : poleReciprocalUnit poles large (u : ℂ) = ((poleTupleMultiset poles).map f).prod := by
    simp only [poleTupleMultiset, Multiset.map_map, Function.comp_def]
    change (∏ k, (1 - poleRatio (poles k) (large k) (u : ℂ))⁻¹) = ∏ k, f (poles k)
    apply Finset.prod_congr rfl
    intro k _
    rw [small_poleRatio_label_canonical (poles k) (large k) hu hδ (hp k) (hratio k)]
  rw [heq]
  exact hreal

#print axioms small_poleRatio_label_canonical
#print axioms poleAmplitude_real
#print axioms poleReciprocalUnit_real

end Hilbert16.ScalarSubdivision
