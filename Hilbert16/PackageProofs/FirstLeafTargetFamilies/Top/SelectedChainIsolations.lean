import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ExactPrefixFar
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainState
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.Retest.PrefixSupport
/-!
# Actual nodes and isolations along the finite selected chain

The neighboring links supply the original earlier-child collections and
isolation records. Their next nodes match the actual chosen nodes, with
common scalar constants at each of the finitely many transitions.
Source: 03-separation.tex:1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Retain every actual earlier collection and matching child isolation. -/
theorem leaf_selected_chain_isolations (ν : Hilbert16.Retest.FlagExponent m)
    (chain : ∀ p, LeafSelectedChainState D ν p)
    (links : ∀ p hp, LeafSelectedChainLink p hp (chain p) (chain ⟨p.val + 1, hp⟩)) :
    ∃ (earlier : ∀ (p : Fin m) (hp : p.val + 1 < m) q,
        EarlierChildrenUpgraded (leafChainNode (chain p) q) (exponentCoordinates m ν p))
      (I : ∀ (p : Fin m) (hp : p.val + 1 < m) q,
        ChildIsolation (leafChainNode (chain p) q) (exponentCoordinates m ν p) (earlier p hp q) hp)
      (K c : ∀ (p : Fin m), p.val + 1 < m → ℝ),
      (∀ p hp, 0 < K p hp) ∧ (∀ p hp, 0 < c p hp) ∧
      ∀ p hp q, HEq (I p hp q).next (leafChainNode (chain ⟨p.val + 1, hp⟩) q) ∧
        (I p hp q).constant = K p hp ∧ (I p hp q).precision = c p hp := by
  have each (p : Fin m) (hp : p.val + 1 < m) :
      ∃ (earlier : ∀ q, EarlierChildrenUpgraded (leafChainNode (chain p) q)
          (exponentCoordinates m ν p))
        (I : ∀ q, ChildIsolation (leafChainNode (chain p) q)
          (exponentCoordinates m ν p) (earlier q) hp) (K c : ℝ),
        0 < K ∧ 0 < c ∧
        ∀ q, HEq (I q).next (leafChainNode (chain ⟨p.val + 1, hp⟩) q) ∧
          (I q).constant = K ∧ (I q).precision = c := by
    obtain ⟨ε, hε, shift, hshift, href, hext, joins, successor, kept, phase,
      growth, offset, constant, far, thresholds, loss, isolations⟩ := links p hp
    exact isolations
  choose earlier I K c hK hc matching using each
  exact ⟨earlier, I, K, c, hK, hc, matching⟩

/-- Actual selected nodes preserve the first selected path, anchor and lift. -/
theorem leaf_selected_chain_node_geometry (ν : Hilbert16.Retest.FlagExponent m)
    (chain : ∀ p, LeafSelectedChainState D ν p)
    (links : ∀ p hp, LeafSelectedChainLink p hp (chain p) (chain ⟨p.val + 1, hp⟩)) :
    ∀ p q, SamePacketPath (leafChainNode (chain C.firstBand) q).test (leafChainNode (chain p) q).test ∧
      (leafChainNode (chain C.firstBand) q).test.workingAnchor ≤
        (leafChainNode (chain p) q).test.workingAnchor ∧
      ((leafChainNode (chain p) q).evaluation ()).lift =
        ((leafChainNode (chain C.firstBand) q).evaluation ()).lift := by
  intro p q
  have geometry :=  leaf_selected_chain_geometry ν chain links p
  let P₀ := leafChainSelected (chain C.firstBand)
  let P := leafChainSelected (chain p)
  refine ⟨?_, ?_, ?_⟩
  · exact leaf_same_path_trans (leaf_same_path_of_heq (P₀.request q) (P₀.tests q))
      (leaf_same_path_trans (geometry.1 q)
        (leaf_same_path_symm (leaf_same_path_of_heq (P.request q) (P.tests q))))
  · rw [leaf_test_anchor_of_heq (P₀.request q) (P₀.tests q),
      leaf_test_anchor_of_heq (P.request q) (P.tests q)]
    exact geometry.2.1 q
  · exact (P.lifts q).trans ((geometry.2.2.1 q).trans (P₀.lifts q).symm)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
