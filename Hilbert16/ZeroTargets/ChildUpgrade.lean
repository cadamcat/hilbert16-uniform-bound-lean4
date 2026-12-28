import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.WeightedMaximumPackage
import Hilbert16.ZeroTargets.SubtreePrelim
/-
Zero subtrees: one child's upgrade from isolation and deeper decay.

Mathematical names only. Given the child's isolation, arbitrary-order
preliminary decay on the child's coupling, left columns there, the child's
zero subtree and a transport function, the frozen source envelope, weighted
maximum and slope-rectangle chain return the preceding-transition upgrade
and transport yields the earlier-child upgrade. The deeper preliminary is
a plain hypothesis standing in for the induction hypothesis; the unfrozen
child-isolation and transport packages are not used. Source:
03-separation.tex:1236–1264.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- One earlier-child upgrade from isolation, deeper decay and transport. -/
noncomputable def childUpgrade_of_isolation {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G c} {hp : p.val + 1 < m}
    (I : ChildIsolation G c earlier hp)
    {B' : CoupledProxyFamily I.next.coupled}
    (growth' : CoupledProxyGrowth I.next.coupled B')
    (ratios' : CoupledSourceRatios I.next.coupled B')
    (L' : CoupledLeftColumns I.next.coupled B' growth')
    (prelim : PreliminaryCoupledDecay I.next.coupled B')
    (zero : ZeroSubtree C.tree (PacketLabel.child p (prefixCoefficients ell p) c))
    (transport : PrecedingTransitionUpgrade I.next.coupled B' →
      EarlierChildUpgrade G c) :
    EarlierChildUpgrade G c := by
  have next_zero : CoupledSubtreeZero C ⟨p.val + 1, hp⟩ (Function.update ell p c) :=
    coupledSubtreeZero_of_child_zero zero
  have S' : CoupledSourceEnvelope I.next.coupled :=
    (Blueprint.Packages.separation_source_envelope_proof I.next.coupled
      I.next.control).some
  let W := (Blueprint.Packages.separation_weighted_maximum_proof I.next.coupled
    I.next.control S' B' growth' ratios' L' prelim).some
  have upgrade : PrecedingTransitionUpgrade I.next.coupled B' :=
    (separation_upgrade_from_weighted I.next.coupled
      I.next.control S' B' growth' ratios' L' W
      (by
        intro i hp t ht
        cases i
        exact (V.free_rules I.next.history).exists_freeNodeRule t)).some
  exact transport upgrade

#print axioms childUpgrade_of_isolation

end Hilbert16.ZeroTargets
