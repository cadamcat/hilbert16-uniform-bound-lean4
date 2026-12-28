import Mathlib.Topology.Order.Compact
import Hilbert16.BoundaryPassages.Jordan
import Hilbert16.BoundaryPassages.PassageGeometry
import Hilbert16.Challenge
/-! # Uniform side changes and oriented intersections -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Hilbert16.Blueprint
open scoped Topology

/-- A curve that enters an open region at every boundary encounter cannot encounter it twice. -/
theorem uniform_entry_frontier_preimage_subsingleton {U : Set Plane} (hU : IsOpen U)
    {I : Set ℝ} (hI : IsPreconnected I) {γ : ℝ → Plane} (hγ : ContinuousOn γ I)
    (hentry : ∀ t ∈ I, γ t ∈ frontier U → ∃ ε > 0,
      (∀ u ∈ Ioo (t - ε) t, γ u ∉ U) ∧ (∀ u ∈ Ioo t (t + ε), γ u ∈ U)) :
    (I ∩ γ ⁻¹' frontier U).Subsingleton := by
  have hno (a b : ℝ) (ha : a ∈ I ∩ γ ⁻¹' frontier U)
      (hb : b ∈ I ∩ γ ⁻¹' frontier U) (hab : a < b) : False := by
    obtain ⟨ε, hε, _, hright⟩ := hentry a ha.1 ha.2
    let r := a + min (ε / 2) ((b - a) / 2)
    have har : a < r := by dsimp [r]; exact lt_add_of_pos_right _ (lt_min (by linarith) (by linarith))
    have hrb : r < b := by have := min_le_right (ε / 2) ((b - a) / 2); dsimp [r]; linarith
    have hrε : r < a + ε := by have := min_le_left (ε / 2) ((b - a) / 2); dsimp [r]; linarith
    have hrU : γ r ∈ U := hright r ⟨har, hrε⟩
    have hinterval : Icc r b ⊆ I := fun t ht =>
      hI.ordConnected.out ha.1 hb.1 ⟨har.le.trans ht.1, ht.2⟩
    let F : Set ℝ := Icc r b ∩ γ ⁻¹' frontier U
    have hFc : IsClosed F :=
      (hγ.mono hinterval).preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier
    have hFcompact : IsCompact F := isCompact_Icc.of_isClosed_subset hFc inter_subset_left
    obtain ⟨c, hc⟩ := hFcompact.exists_isLeast ⟨b, ⟨⟨hrb.le, le_rfl⟩, hb.2⟩⟩
    have hrc : r < c := by
      have hrcle := hc.1.1.1
      rcases hrcle.lt_or_eq with hlt | heq
      · exact hlt
      · have hnot := (disjoint_frontier_iff_isOpen.mpr hU).le_bot ⟨hc.1.2, heq ▸ hrU⟩
        exact hnot.elim
    have hnocross : ∀ t ∈ Ico r c, γ t ∉ frontier U := by
      intro t ht htf
      have hct := hc.2 (show t ∈ F from ⟨⟨ht.1, ht.2.le.trans hc.1.1.2⟩, htf⟩)
      exact (not_lt_of_ge hct ht.2)
    have hsub : γ '' Ico r c ⊆ U := subset_of_connected_avoids_frontier
      (isPreconnected_Ico.image γ (hγ.mono (fun t ht => hinterval ⟨ht.1, ht.2.le.trans hc.1.1.2⟩)))
      hU ⟨γ r, ⟨r, ⟨le_rfl, hrc⟩, rfl⟩, hrU⟩ (by
        rintro w ⟨t, ht, rfl⟩
        exact hnocross t ht)
    have hcI : c ∈ I := hinterval hc.1.1
    obtain ⟨δ, hδ, hleft, _⟩ := hentry c hcI hc.1.2
    let u := c - min (δ / 2) ((c - r) / 2)
    have huc : u < c := by
      dsimp [u]
      exact sub_lt_self _ (lt_min (by linarith) (by linarith))
    have hru : r ≤ u := by
      have := min_le_right (δ / 2) ((c - r) / 2)
      dsimp [u]
      linarith
    have hcuδ : c - δ < u := by
      have := min_le_left (δ / 2) ((c - r) / 2)
      dsimp [u]
      linarith
    exact hleft u ⟨hcuδ, huc⟩ (hsub ⟨u, ⟨hru, huc⟩, rfl⟩)
  intro a ha b hb
  rcases lt_trichotomy a b with hab | hab | hab
  · exact (hno a b ha hb hab).elim
  · exact hab
  · exact (hno b a hb ha hab).elim

/-- The same conclusion holds when every encounter leaves the region. -/
theorem uniform_exit_frontier_preimage_subsingleton {U : Set Plane} (hU : IsOpen U)
    {I : Set ℝ} (hI : IsPreconnected I) {γ : ℝ → Plane} (hγ : ContinuousOn γ I)
    (hexit : ∀ t ∈ I, γ t ∈ frontier U → ∃ ε > 0,
      (∀ u ∈ Ioo (t - ε) t, γ u ∈ U) ∧ (∀ u ∈ Ioo t (t + ε), γ u ∉ U)) :
    (I ∩ γ ⁻¹' frontier U).Subsingleton := by
  have hIneg : IsPreconnected ((fun t : ℝ => -t) '' I) :=
    hI.image _ continuous_neg.continuousOn
  have hγneg : ContinuousOn (fun t => γ (-t)) ((fun t : ℝ => -t) '' I) :=
    hγ.comp continuous_neg.continuousOn (by rintro t ⟨u, hu, rfl⟩; simpa using hu)
  have hsub := uniform_entry_frontier_preimage_subsingleton hU hIneg hγneg (by
    intro t ht htf
    obtain ⟨s, hs, hst⟩ := ht
    have hneg : -t ∈ I := by simpa only [← hst, neg_neg] using hs
    obtain ⟨ε, hε, hleft, hright⟩ := hexit (-t) hneg htf
    refine ⟨ε, hε, ?_, ?_⟩
    · intro u hu
      exact hright (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · intro u hu
      exact hleft (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  intro a ha b hb
  have hab := hsub (show -a ∈ (fun t : ℝ => -t) '' I ∩ (fun t => γ (-t)) ⁻¹' frontier U
      from ⟨⟨a, ha.1, rfl⟩, by simpa only [Set.mem_preimage, neg_neg] using ha.2⟩)
    (show -b ∈ (fun t : ℝ => -t) '' I ∩ (fun t => γ (-t)) ⁻¹' frontier U
      from ⟨⟨b, hb.1, rfl⟩, by simpa only [Set.mem_preimage, neg_neg] using hb.2⟩)
  exact neg_injective hab

#print axioms uniform_entry_frontier_preimage_subsingleton
#print axioms uniform_exit_frontier_preimage_subsingleton

end Hilbert16.BoundaryPassages
