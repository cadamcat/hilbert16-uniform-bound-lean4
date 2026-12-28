import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.ZeroSubtreePreliminary.EarlierChild
/-!
# Returning an earlier zero child's raw upgrade

Choose a safe column on the fixed child's coupling at a later working
anchor, use its preliminary orders in the weighted estimate, then retain
the original raw function and selected path in the preceding upgrade.
Source: 03-separation.tex:799–817,909–1058,1243–1256.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell}
  {c : ℝ} {hp : p.val + 1 < m}

include hp in
theorem zero_child_upgrade (earlier : EarlierChildrenUpgraded G c)
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c)) :
    Nonempty (EarlierChildUpgrade G c) := by
  apply Hilbert16.PackageProofs.ZeroSubtreePreliminary.earlier_child_upgrade_of_preliminary
    earlier zero
  intro I B
  have next_zero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c) := by
    unfold CoupledSubtreeZero
    rw [← child_label_next_prefix p ell c hp]
    exact zero
  exact Packages.separation_zero_subtree_preliminary D V I.next.coupled
    (SelectedCoupledFamily.singleton I.next) I.next.control B next_zero

end Hilbert16.PackageProofs.FirstLeafIsolation
