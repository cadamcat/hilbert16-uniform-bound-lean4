import Hilbert16.ScalarSubdivision.ConjugatePoleMultisets
/-! # Real roots and conjugate pairs in symmetric complex multisets -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

def realPoleMultiset (s : Multiset ℂ) : Multiset ℂ := s.filter (fun z => z.im = 0)

def upperPoleMultiset (s : Multiset ℂ) : Multiset ℂ := s.filter (fun z => 0 < z.im)

def lowerPoleMultiset (s : Multiset ℂ) : Multiset ℂ := s.filter (fun z => z.im < 0)

theorem poleMultiset_halfplane_decomposition (s : Multiset ℂ) :
    s = realPoleMultiset s + upperPoleMultiset s + lowerPoleMultiset s := by
  classical
  apply Multiset.ext.mpr
  intro z
  rcases lt_trichotomy z.im 0 with h | h | h
  · simp [realPoleMultiset, upperPoleMultiset, lowerPoleMultiset, Multiset.count_filter,
      h, ne_of_lt h, not_lt_of_ge h.le]
  · simp [realPoleMultiset, upperPoleMultiset, lowerPoleMultiset, Multiset.count_filter, h]
  · simp [realPoleMultiset, upperPoleMultiset, lowerPoleMultiset, Multiset.count_filter,
      h, ne_of_gt h, not_lt_of_ge h.le]

theorem lowerPoleMultiset_eq_conjugate_upper (s : Multiset ℂ)
    (hs : s.map (starRingEnd ℂ) = s) :
    lowerPoleMultiset s = (upperPoleMultiset s).map (starRingEnd ℂ) := by
  have h := congrArg (Multiset.filter (fun z : ℂ => z.im < 0)) hs
  rw [Multiset.filter_map] at h
  have hpred : (fun z : ℂ => (fun w : ℂ => w.im < 0) ((starRingEnd ℂ) z)) =
      (fun z : ℂ => 0 < z.im) := by
    funext z
    simp
  simpa only [Function.comp_def, hpred, lowerPoleMultiset, upperPoleMultiset] using h.symm

/-- Filtering by half-planes groups all conjugate roots without losing
their multiplicities. Source: 09-subdivision.tex:223–233. -/
theorem conjugate_multiset_product_grouping (s : Multiset ℂ)
    (hs : s.map (starRingEnd ℂ) = s) (f : ℂ → ℂ) :
    (s.map f).prod = ((realPoleMultiset s).map f).prod *
      ((upperPoleMultiset s).map (fun z => f z * f ((starRingEnd ℂ) z))).prod := by
  calc
    (s.map f).prod = ((realPoleMultiset s).map f).prod *
        ((upperPoleMultiset s).map f).prod * ((lowerPoleMultiset s).map f).prod := by
      conv_lhs => rw [poleMultiset_halfplane_decomposition s]
      simp only [Multiset.map_add, Multiset.prod_add]
    _ = ((realPoleMultiset s).map f).prod *
        ((upperPoleMultiset s).map f).prod *
          ((upperPoleMultiset s).map (fun z => f ((starRingEnd ℂ) z))).prod := by
      rw [lowerPoleMultiset_eq_conjugate_upper s hs, Multiset.map_map]
      rfl
    _ = _ := by rw [Multiset.prod_map_mul]; ring

theorem conjugate_multiset_product_real (s : Multiset ℂ)
    (hs : s.map (starRingEnd ℂ) = s) (f : ℂ → ℂ)
    (hf : ∀ z, f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (f z)) :
    ((s.map f).prod).im = 0 := by
  have hstar : (starRingEnd ℂ) ((s.map f).prod) = (s.map f).prod := by
    rw [← Multiset.prod_hom]
    simp only [Multiset.map_map, Function.comp_def]
    simp_rw [← hf]
    change (s.map (f ∘ (starRingEnd ℂ))).prod = (s.map f).prod
    rw [← Multiset.map_map, hs]
  have him := congrArg Complex.im hstar
  change -((s.map f).prod).im = ((s.map f).prod).im at him
  linarith

#print axioms conjugate_multiset_product_grouping
#print axioms conjugate_multiset_product_real

end Hilbert16.ScalarSubdivision
