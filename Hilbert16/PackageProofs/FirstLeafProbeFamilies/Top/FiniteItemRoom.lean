import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.AnnouncedItems
import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.ChildItems
import Hilbert16.RootTargets.RootRequest
/-!
# Ordinary rooms for the finite requested item domains

The root request and the finite child transitions use a fixed finite list
of labels, transitions and collar uses. Their item domains share a complex
neighbourhood of the ordinary germ point, chosen before the test families.
Source: 03-separation.tex:91–98,1065–1116,1146–1162,1211–1224.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The domains of the first-band request: the domains of its root labels. -/
private def leafChainRootItems (C : PacketCore Tag F n b) : Set (Set (ComplexSpace n)) :=
  ⋃ x ∈ (↑(Hilbert16.RootTargets.rootLabels m) : Set (Bool × PacketLabel m)),
    {U | U ∈ C.labelDomains x}

open scoped Classical in
/-- All item domains of the first-leaf chain, over every band and every budget point of the
earlier children and the leaf's own exponent. -/
def firstLeafItemDomains (C : PacketCore Tag F n b) (ell : Space m) :
    Set (Set (ComplexSpace n)) :=
  (leafChainRootItems C ∪
    ⋃ p : Fin m, ⋃ c ∈ insert (ell p) (earlierChildSet C p ell (ell p)),
      (↑(probeChildDomains C ell p c).toFinset : Set (Set (ComplexSpace n)))) ∪
    {U | U ∈ probeAnnouncedDomains C ell}

/-- Every selected or earlier child domain belongs to the prechosen finite list. -/
theorem probeChildDomains_item_mem (C : PacketCore Tag F n b) (ell : Space m)
    (p : Fin m) (a : ℝ)
    (ha : a = ell p ∨ a ∈ earlierChildSet C p ell (ell p))
    {U : Set (ComplexSpace n)} (hU : U ∈ probeChildDomains C ell p a) :
    U ∈ firstLeafItemDomains C ell := by
  classical
  apply Set.mem_union_left
  apply Set.mem_union_right
  apply Set.mem_iUnion.2 ⟨p, ?_⟩
  exact Set.mem_iUnion₂.2 ⟨a, by simpa using ha, by simpa using hU⟩

/-- Every root-label domain belongs to the fixed finite list.
Source: 03-separation.tex:91–98,1211–1224. -/
theorem root_label_item_mem (C : PacketCore Tag F n b) (ell : Space m)
    {x : Bool × PacketLabel m} (hx : x ∈ Hilbert16.RootTargets.rootLabels m)
    {U : Set (ComplexSpace n)} (hU : U ∈ C.labelDomains x) :
    U ∈ firstLeafItemDomains C ell := by
  unfold firstLeafItemDomains leafChainRootItems
  exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_iUnion₂.2 ⟨x, Finset.mem_coe.2 hx, hU⟩))

theorem announced_domain_item_mem (C : PacketCore Tag F n b) (ell : Space m)
    {U : Set (ComplexSpace n)} (mem : U ∈ probeAnnouncedDomains C ell) :
    U ∈ firstLeafItemDomains C ell :=
  Set.mem_union_right _ mem

private theorem firstLeafItemDomains_finite (C : PacketCore Tag F n b) (ell : Space m) :
    (firstLeafItemDomains C ell).Finite := by
  unfold firstLeafItemDomains leafChainRootItems
  exact (((Finset.finite_toSet _).biUnion fun x _ => List.finite_toSet _).union
    (Set.finite_iUnion fun p => ((earlierChildSet_finite C p ell (ell p)).insert (ell p)).biUnion
      fun c _ => Finset.finite_toSet _)).union (List.finite_toSet _)

private theorem firstLeafItemDomains_nhds (C : PacketCore Tag F n b) (ell : Space m) :
    ∀ U ∈ firstLeafItemDomains C ell, U ∈ 𝓝 (fun j => (b j : ℂ)) := by
  intro U hU
  unfold firstLeafItemDomains leafChainRootItems at hU
  rcases hU with (hU | hU) | hU
  · obtain ⟨x, _, hx⟩ := Set.mem_iUnion₂.1 hU
    exact C.labelDomains_nhds x U hx
  · obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hU
    obtain ⟨c, _, hc⟩ := Set.mem_iUnion₂.1 hp
    exact probeChildDomains_nhds C ell p c U (by simpa using hc)
  · exact probeAnnouncedDomains_nhds C ell U hU

/-- A small closed ball about the germ lies in every item domain of the first-leaf chain. -/
private theorem firstLeafItemDomains_ball (C : PacketCore Tag F n b) (ell : Space m) :
    ∃ r : ℝ, 0 < r ∧
      ∀ U ∈ firstLeafItemDomains C ell, Metric.closedBall (fun j => (b j : ℂ)) r ⊆ U := by
  have hmem : ⋂₀ firstLeafItemDomains C ell ∈ 𝓝 (fun j => (b j : ℂ)) :=
    (Filter.sInter_mem (firstLeafItemDomains_finite C ell)).2 (firstLeafItemDomains_nhds C ell)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  exact ⟨ε / 2, half_pos hε, fun U hU =>
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans
      (hball.trans (Set.sInter_subset_of_mem hU))⟩


/-- Shrink any previously chosen positive radius to fit every item domain
of the fixed finite calculation. The new radius still has positive slack.
Source: 03-separation.tex:91–98,1065–1116,1146–1162,1211–1224. -/
theorem first_leaf_item_radius (C : PacketCore Tag F n b) (ell : Space m)
    (r : ℝ) (hr : 0 < r) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧
      ∀ U ∈ firstLeafItemDomains C ell, Metric.closedBall (fun j => (b j : ℂ)) ρ ⊆ U := by
  obtain ⟨ε, hε, hεroom⟩ := firstLeafItemDomains_ball C ell
  refine ⟨min r ε, lt_min hr hε, min_le_left _ _, fun U hU => ?_⟩
  exact (Metric.closedBall_subset_closedBall (min_le_right r ε)).trans (hεroom U hU)

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
