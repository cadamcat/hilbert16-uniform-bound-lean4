import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-!
# Increasing traversal of the finite earlier-child set

Each earlier child is processed after all strictly earlier children.
Source: 03-separation.tex:1236–1256.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation

open Set Filter Hilbert16.Blueprint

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

/-- All earlier children are upgraded once each child follows from earlier ones. -/
noncomputable def earlierUpgrades_of_step {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    (step : ∀ c ∈ earlierChildSet C p ell a,
      (∀ c' ∈ earlierChildSet C p ell a, c' < c → EarlierChildUpgrade G c') →
      EarlierChildUpgrade G c) :
    EarlierChildrenUpgraded G a := by
  classical
  have hfin := earlierChildSet_finite C p ell a
  have hfold := finset_strong_induction (S := hfin.toFinset)
    (P := fun c => Nonempty (EarlierChildUpgrade G c)) (by
      intro c hc below
      have hcS : c ∈ earlierChildSet C p ell a := hfin.mem_toFinset.mp hc
      refine ⟨step c hcS (fun c' hc'S hlt => ?_)⟩
      exact Classical.choice (below c' (hfin.mem_toFinset.mpr hc'S) hlt))
  intro c hc
  exact Classical.choice (hfold c (hfin.mem_toFinset.mpr hc))

end Hilbert16.PackageProofs.FirstLeafIsolation
