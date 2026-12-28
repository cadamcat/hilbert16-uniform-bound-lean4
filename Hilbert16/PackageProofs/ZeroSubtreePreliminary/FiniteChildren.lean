import Mathlib.Data.Finset.Max
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.Root
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
/-!
# Finite earlier children of a zero subtree

Every child inherits the zero subtree. The finite set of earlier children
is processed in increasing order, so each step uses only earlier upgrades.
Source: 03-separation.tex:1240–1256.
-/

noncomputable section
namespace Hilbert16.PackageProofs.ZeroSubtreePreliminary
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- A zero prefix has a zero subtree at every child.
Source: 03-separation.tex:1240–1252. -/
theorem child_zero_of_subtree_zero {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    {p : Fin m} {ell : Space m}
    (zero : ZeroSubtree C.tree ⟨p.castSucc, prefixCoefficients ell p⟩) (c : ℝ) :
    ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c) := by
  intro sign ν hmatch
  apply zero sign ν
  intro i
  have h := hmatch (Fin.castSucc i)
  simp only [PacketLabel.child, Fin.snoc_castSucc] at h
  exact h

/-- A finite ordered set is exhausted by steps that use only earlier
members. Source: 03-separation.tex:1240–1254. -/
theorem finite_ordered_induction {α : Type} [LinearOrder α] {S : Finset α}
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
    have hle := Finset.min'_le _ _ hc'T
    exact absurd hle (not_le_of_gt hlt)
  have hmP : P ((S.filter fun x => ¬ P x).min' hTne) := by
    apply step
    · exact (Finset.mem_filter.mp (Finset.min'_mem _ hTne)).1
    · exact hmin
  exact (Finset.mem_filter.mp (Finset.min'_mem _ hTne)).2 hmP

/-- The finite earlier-child set is passed using its exact earlier-child
upgrade records. Source: 03-separation.tex:1240–1254. -/
def earlier_upgrades_of_step {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ}
    (step : ∀ c ∈ earlierChildSet C p ell a,
      (∀ c' ∈ earlierChildSet C p ell a, c' < c → EarlierChildUpgrade G c') →
      EarlierChildUpgrade G c) : EarlierChildrenUpgraded G a := by
  classical
  have hfin := earlierChildSet_finite C p ell a
  have hfold := finite_ordered_induction (S := hfin.toFinset)
    (P := fun c => Nonempty (EarlierChildUpgrade G c)) (by
      intro c hc below
      refine ⟨step c (hfin.mem_toFinset.mp hc) (fun c' hc' hlt => ?_)⟩
      exact Classical.choice (below c' (hfin.mem_toFinset.mpr hc') hlt))
  intro c hc
  exact Classical.choice (hfold c (hfin.mem_toFinset.mpr hc))

end Hilbert16.PackageProofs.ZeroSubtreePreliminary
