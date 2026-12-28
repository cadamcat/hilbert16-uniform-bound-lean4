import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainIsolations
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainState
import Hilbert16.Retest.PrefixSupport
/-!
# The fixed ordinary room along the actual selected chain

Every actual selected prefix keeps its family's request. All ordinary inputs
therefore remain in the compact room fixed before the finite induction.
Source: 03-separation.tex:1128–1147,1288–1299,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- The common room controls every family and every actual selected node. -/
theorem leaf_selected_chain_room (ν : Hilbert16.Retest.FlagExponent m)
    (chain : ∀ p, LeafSelectedChainState D ν p)
    (links : ∀ p hp, LeafSelectedChainLink p hp (chain p) (chain ⟨p.val + 1, hp⟩))
    (K : Set (ComplexSpace n))
    (root : (leafChainRequest (chain C.firstBand)).ordinary.larger ⊆ K) :
    (∀ p, (leafChainRequest (chain p)).ordinary.larger ⊆ K) ∧
      ∀ p q, (leafChainNode (chain p) q).request.ordinary.larger ⊆ K := by
  have rooms := fun p => (leaf_selected_chain_geometry ν chain links p).2.2.2.trans root
  refine ⟨rooms, ?_⟩
  intro p q
  change ((leafChainSelected (chain p)).selected q).request.ordinary.larger ⊆ K
  rw [(leafChainSelected (chain p)).request q]
  exact rooms p

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
