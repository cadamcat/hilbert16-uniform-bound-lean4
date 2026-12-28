import Mathlib.Data.Finset.Max
import Hilbert16.ZeroTargets.Pending.ReadyConj
/-
Zero subtrees: finite strong induction for passing earlier children.

Mathematical names only. The downward induction passes finitely many
earlier sibling children in increasing order: each child is handled
assuming all strictly earlier ones are done. That finite fold is pure
order theory, factored here so the remaining analytic work is exactly
the single-child step. Source: 03-separation.tex:1236–1264.
-/
namespace Hilbert16.ZeroTargets

/-- Strong induction on the elements of a finset: each element follows from
all strictly earlier ones. -/
theorem finset_strong_induction {α : Type} [LinearOrder α] {S : Finset α}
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

#print axioms finset_strong_induction

end Hilbert16.ZeroTargets
