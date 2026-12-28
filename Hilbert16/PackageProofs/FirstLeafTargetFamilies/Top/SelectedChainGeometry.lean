import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.NativeSelectedChain
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedChainState
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.SelectedSuccessorUpgrades
import Hilbert16.Retest.PrefixSupport
/-!
# Physical paths and ordinary rooms along the selected chain

All finite selected states preserve the original physical path and lifts.
Their anchors move forward and their ordinary rooms stay in the fixed room.
Source: 03-separation.tex:1288–1299,1335–1407.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Every state remains on the same physical path inside the initial room. -/
theorem leaf_selected_chain_geometry (ν : Hilbert16.Retest.FlagExponent m)
    (chain : ∀ p, LeafSelectedChainState D ν p) :
    (∀ p hp, LeafSelectedChainLink p hp (chain p) (chain ⟨p.val + 1, hp⟩)) →
    ∀ p,
      (∀ q, SamePacketPath ((leafChainFamily (chain C.firstBand)).family.test q)
        ((leafChainFamily (chain p)).family.test q)) ∧
      (∀ q, ((leafChainFamily (chain C.firstBand)).family.test q).workingAnchor ≤
        ((leafChainFamily (chain p)).family.test q).workingAnchor) ∧
      (∀ q, ((leafChainFamily (chain p)).evaluation q).lift =
        ((leafChainFamily (chain C.firstBand)).evaluation q).lift) ∧
      (leafChainRequest (chain p)).ordinary.larger ⊆
        (leafChainRequest (chain C.firstBand)).ordinary.larger := by
  intro links
  let Reach (p : Fin m) : Prop :=
    (∀ q, SamePacketPath ((leafChainFamily (chain C.firstBand)).family.test q)
      ((leafChainFamily (chain p)).family.test q)) ∧
    (∀ q, ((leafChainFamily (chain C.firstBand)).family.test q).workingAnchor ≤
      ((leafChainFamily (chain p)).family.test q).workingAnchor) ∧
    (∀ q, ((leafChainFamily (chain p)).evaluation q).lift =
      ((leafChainFamily (chain C.firstBand)).evaluation q).lift) ∧
    (leafChainRequest (chain p)).ordinary.larger ⊆
      (leafChainRequest (chain C.firstBand)).ordinary.larger
  have all : ∀ v (hv : v < m), Reach ⟨v, hv⟩ := by
    intro v
    induction v with
    | zero =>
      intro hv
      have hroot : (⟨0, hv⟩ : Fin m) = C.firstBand := Fin.ext C.firstBand_zero.symm
      rw [hroot]
      exact ⟨(fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩), (fun _ => le_rfl),
        (fun _ => rfl), Subset.rfl⟩
    | succ v ih =>
      intro hv
      let prev : Fin m := ⟨v, by omega⟩
      have old := ih prev.isLt
      obtain ⟨ε, hε, shift, hshift, href, hext, joins, successor, rest⟩ := links prev hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro q
        exact leaf_same_path_trans (old.1 q) (successor q).1
      · intro q
        rw [(successor q).2.1]
        exact (old.2.1 q).trans (le_add_of_nonneg_right hshift)
      · intro q
        exact (successor q).2.2.1.trans (old.2.2.1 q)
      · exact hext.1.2.2.2.2.2.2.2.2.2.2.2.2.1 |>.trans old.2.2.2
  intro p
  exact all p.val p.isLt

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
