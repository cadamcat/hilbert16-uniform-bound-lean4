import Hilbert16.BoundaryPassages.Jordan
import Hilbert16.Challenge
/-! # The two regions in a straightening chart -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Filter Hilbert16.Blueprint
open scoped Topology

def chartRectangle (s r : ℝ) : Set Plane := Ioo (s - r) (s + r) ×ˢ Ioo (-r) r

theorem chartRectangle_isOpen (s r : ℝ) : IsOpen (chartRectangle s r) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem chartRectangle_mem {s r : ℝ} (hr : 0 < r) : (s, 0) ∈ chartRectangle s r := by
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hr⟩⟩

/-- If the axis of a rectangular chart is exactly the separating curve,
the two connected half-rectangles are its two distinct complementary regions. -/
theorem separating_chart_sides {U V C : Set Plane}
    (hU : IsOpen U) (hV : IsOpen V) (hdisj : Disjoint U V) (hcover : U ∪ V = Cᶜ)
    (e : OpenPartialHomeomorph Plane Plane) {s r : ℝ} (hr : 0 < r)
    (hsource : chartRectangle s r ⊆ e.source)
    (haxis : ∀ p ∈ chartRectangle s r, e p ∈ C ↔ p.2 = 0)
    (hfrontU : e (s, 0) ∈ frontier U) (hfrontV : e (s, 0) ∈ frontier V) :
    (∀ p ∈ chartRectangle s r, e p ∈ U ↔ 0 < p.2) ∨
      (∀ p ∈ chartRectangle s r, e p ∈ U ↔ p.2 < 0) := by
  let P : Set Plane := Ioo (s - r) (s + r) ×ˢ Ioo 0 r
  let N : Set Plane := Ioo (s - r) (s + r) ×ˢ Ioo (-r) 0
  have hPsub : P ⊆ chartRectangle s r := fun p hp =>
    ⟨hp.1, ⟨by linarith [hp.2.1], hp.2.2⟩⟩
  have hNsub : N ⊆ chartRectangle s r := fun p hp =>
    ⟨hp.1, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
  have hnotC (w : Plane) (hw : w ∈ U ∪ V) : w ∉ C := by
    rw [hcover] at hw
    exact hw
  have hPreg : e '' P ⊆ U ∨ e '' P ⊆ V := by
    apply IsPreconnected.subset_or_subset hU hV hdisj
    · rintro w ⟨p, hp, rfl⟩
      rw [hcover]
      exact fun hc => (ne_of_gt hp.2.1) ((haxis p (hPsub hp)).mp hc)
    · exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image e
        (e.continuousOn.mono (hPsub.trans hsource))
  have hNreg : e '' N ⊆ U ∨ e '' N ⊆ V := by
    apply IsPreconnected.subset_or_subset hU hV hdisj
    · rintro w ⟨p, hp, rfl⟩
      rw [hcover]
      exact fun hc => (ne_of_lt hp.2.2) ((haxis p (hNsub hp)).mp hc)
    · exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image e
        (e.continuousOn.mono (hNsub.trans hsource))
  have hWopen := e.isOpen_image_of_subset_source (chartRectangle_isOpen s r) hsource
  have hWmem : e (s, 0) ∈ e '' chartRectangle s r :=
    ⟨(s, 0), chartRectangle_mem hr, rfl⟩
  have hmeetU := mem_closure_iff.mp (frontier_subset_closure hfrontU) _ hWopen hWmem
  have hmeetV := mem_closure_iff.mp (frontier_subset_closure hfrontV) _ hWopen hWmem
  have hhalf (p : Plane) (hp : p ∈ chartRectangle s r) (hc : e p ∉ C) : p ∈ P ∨ p ∈ N := by
    have hn : p.2 ≠ 0 := fun hz => hc ((haxis p hp).mpr hz)
    rcases hn.lt_or_gt with hn | hn
    · exact Or.inr ⟨hp.1, hp.2.1, hn⟩
    · exact Or.inl ⟨hp.1, hn, hp.2.2⟩
  have hnotUU : ¬ (e '' P ⊆ U ∧ e '' N ⊆ U) := by
    rintro ⟨hP, hN⟩
    obtain ⟨w, ⟨p, hp, rfl⟩, hw⟩ := hmeetV
    rcases hhalf p hp (hnotC _ (Or.inr hw)) with h | h
    · exact Set.disjoint_left.mp hdisj (hP ⟨p, h, rfl⟩) hw
    · exact Set.disjoint_left.mp hdisj (hN ⟨p, h, rfl⟩) hw
  have hnotVV : ¬ (e '' P ⊆ V ∧ e '' N ⊆ V) := by
    rintro ⟨hP, hN⟩
    obtain ⟨w, ⟨p, hp, rfl⟩, hw⟩ := hmeetU
    rcases hhalf p hp (hnotC _ (Or.inl hw)) with h | h
    · exact Set.disjoint_left.mp hdisj hw (hP ⟨p, h, rfl⟩)
    · exact Set.disjoint_left.mp hdisj hw (hN ⟨p, h, rfl⟩)
  rcases hPreg with hP | hP <;> rcases hNreg with hN | hN
  · exact (hnotUU ⟨hP, hN⟩).elim
  · left
    intro p hp
    constructor
    · intro hw
      rcases hhalf p hp (hnotC _ (Or.inl hw)) with h | h
      · exact h.2.1
      · exact (Set.disjoint_left.mp hdisj hw (hN ⟨p, h, rfl⟩)).elim
    · intro hpos
      exact hP ⟨p, ⟨hp.1, hpos, hp.2.2⟩, rfl⟩
  · right
    intro p hp
    constructor
    · intro hw
      rcases hhalf p hp (hnotC _ (Or.inl hw)) with h | h
      · exact (Set.disjoint_left.mp hdisj hw (hP ⟨p, h, rfl⟩)).elim
      · exact h.2.2
    · intro hneg
      exact hN ⟨p, ⟨hp.1, hp.2.1, hneg⟩, rfl⟩
  · exact (hnotVV ⟨hP, hN⟩).elim

#print axioms separating_chart_sides

end Hilbert16.BoundaryPassages
