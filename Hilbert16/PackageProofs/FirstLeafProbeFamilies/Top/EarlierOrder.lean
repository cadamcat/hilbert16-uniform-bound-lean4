import Mathlib.Data.Finset.Max
/-!
# Increasing induction over a finite ordered set

A finite nonempty set of failing elements has a least element.
Source: 03-separation.tex:1236–1256.
-/

namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

/-- Each member of a finite ordered set follows from its smaller members. -/
theorem probe_finset_strong_induction {α : Type} [LinearOrder α] {S : Finset α}
    {P : α → Prop}
    (step : ∀ c ∈ S, (∀ c' ∈ S, c' < c → P c') → P c) :
    ∀ c ∈ S, P c := by
  classical
  by_contra hcon
  simp only [not_forall] at hcon
  obtain ⟨c, hcS, hnc⟩ := hcon
  have hTne : (S.filter fun x => ¬ P x).Nonempty :=
    ⟨c, Finset.mem_filter.mpr ⟨hcS, hnc⟩⟩
  have hmin : ∀ c' ∈ S, c' < (S.filter fun x => ¬ P x).min' hTne → P c' := by
    intro c' hc'S hlt
    by_contra hnc'
    have hc'T : c' ∈ S.filter fun x => ¬ P x :=
      Finset.mem_filter.mpr ⟨hc'S, hnc'⟩
    have hle : (S.filter fun x => ¬ P x).min' hTne ≤ c' :=
      Finset.min'_le _ _ hc'T
    exact absurd hle (not_le_of_gt hlt)
  have hmP : P ((S.filter fun x => ¬ P x).min' hTne) := by
    apply step
    · have hmem := Finset.min'_mem _ hTne
      rw [Finset.mem_filter] at hmem
      exact hmem.1
    · exact hmin
  have hmem := Finset.min'_mem _ hTne
  rw [Finset.mem_filter] at hmem
  exact hmem.2 hmP

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
