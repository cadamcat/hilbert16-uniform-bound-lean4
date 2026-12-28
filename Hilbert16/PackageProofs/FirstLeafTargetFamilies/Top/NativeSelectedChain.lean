import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.FiniteDependentChainFromZero
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainState
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainSuccessor
import Hilbert16.Retest.PrefixSupport
/-!
# Compatible finite selected families from the actual root

Dependent choice constructs every selected family together with the actual
matching isolation between neighboring states. The prescribed root remains
unchanged throughout the finite construction.
Source: 03-separation.tex:1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Construct all selected states and actual adjacent isolations jointly. -/
theorem leaf_selected_chain_from_state (ν : Hilbert16.Retest.FlagExponent m)
    (first : FirstPairedExponent C ν) (initial : LeafSelectedChainState D ν C.firstBand) :
    ∃ chain : ∀ p, LeafSelectedChainState D ν p,
      chain C.firstBand = initial ∧
      ∀ p hp, LeafSelectedChainLink p hp (chain p) (chain ⟨p.val + 1, hp⟩) := by
  exact leaf_finite_dependent_chain_from_zero (LeafSelectedChainState D ν) C.firstBand
    C.firstBand_zero (fun p hp => LeafSelectedChainLink p hp) initial
    (fun p hp X => leaf_selected_chain_successor ν first p hp X)

/-- The original root supplies every control needed by the finite chain. -/
theorem leaf_native_selected_chain {R : PacketRequest m n k b}
    (ν : Hilbert16.Retest.FlagExponent m) (first : FirstPairedExponent C ν)
    (S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R)
    (G : CoupledFamily S.family S.evaluation C.firstBand (exponentCoordinates m ν))
    (Q : CoupledQuantitativeControl G) (P : SelectedCoupledFamily D.pathSupply G)
    (offset : ℝ) (ready : leafChainControls D ν S G Q P offset) :
    ∃ chain : ∀ p, LeafSelectedChainState D ν p,
      chain C.firstBand = ⟨R, S, G, Q, P, offset, ready⟩ ∧
      ∀ p hp, LeafSelectedChainLink p hp (chain p) (chain ⟨p.val + 1, hp⟩) := by
  exact leaf_selected_chain_from_state ν first ⟨R, S, G, Q, P, offset, ready⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
