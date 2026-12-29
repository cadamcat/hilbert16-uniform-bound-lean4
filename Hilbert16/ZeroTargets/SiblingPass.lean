import Hilbert16.ZeroTargets.SubtreePrelim
import Hilbert16.Separation.SourceRatiosPackage
import Hilbert16.ZeroTargets.EarlierFold
import Hilbert16.ZeroTargets.ChildZero
/-
Zero subtrees: the full finite-sibling pass from per-child constructors.

Mathematical names only. The fold needs one upgrade per earlier child from
strictly earlier ones; each upgrade comes from the child's isolation, the
frozen envelope/proxy/growth/ratio chain on the child's coupling, deeper
left columns and preliminary decay, the free child zero subtree and a
transport function. Only the isolation, deeper columns/preliminary and
transport remain as explicit per-child premises. Source:
03-separation.tex:1236–1264.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Deeper preliminary decay for the sibling pass from the depth hypothesis. -/
theorem siblingPrelim_of_depthIH {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {Gₚ : SelectedCoupledPrefix V p ell} {a' : ℝ}
    (d : ℕ) (hd : m - p.val = d + 1) (hp : p.val + 1 < m)
    (IH : ∀ (p' : Fin m), m - p'.val = d →
      ∀ (R' : PacketRequest m n k b) (ι' : Type)
        (A' : ControlledPacketTests F b R' ι')
        (E' : ∀ i, PacketEvaluation C (A'.test i)) (ell' : Space m)
        (G' : CoupledFamily A' E' p' ell')
        (_selection' : SelectedCoupledFamily V G')
        (_Q' : CoupledQuantitativeControl G')
        (B' : CoupledProxyFamily G') (_zero' : CoupledSubtreeZero C p' ell'),
      PreliminaryCoupledDecay G' B')
    (zeroTop : CoupledSubtreeZero C p ell) :
    ∀ (c : ℝ) (_hmem : c ∈ earlierChildSet C p ell a')
      (earlierC : EarlierChildrenUpgraded Gₚ c)
      (I' : ChildIsolation Gₚ c earlierC hp) (B' : CoupledProxyFamily I'.next.coupled),
      PreliminaryCoupledDecay I'.next.coupled B' := by
  intro c hmem ec I' B'
  have hdepth : m - (⟨p.val + 1, hp⟩ : Fin m).val = d := by
    show m - (p.val + 1) = d
    have hlt := p.isLt
    omega
  have hzero : CoupledSubtreeZero C (⟨p.val + 1, hp⟩ : Fin m)
      (Function.update ell p c) :=
    coupledSubtreeZero_of_child_zero (childZero_of_subtreeZero zeroTop c)
  exact IH (⟨p.val + 1, hp⟩ : Fin m) hdepth
    ((V.state I'.next.history).request) Unit
    ((V.state I'.next.history).family) ((V.state I'.next.history).evaluation)
    (Function.update ell p c) (I'.next.coupled)
    (SelectedCoupledFamily.singleton I'.next) (I'.next.control) B' hzero

end Hilbert16.ZeroTargets
