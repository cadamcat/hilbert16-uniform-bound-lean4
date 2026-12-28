import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.WeightedMaximumPackage
/-
Zero subtrees: exact root value from preliminary decay.

Mathematical names only. Once arbitrary-order preliminary decay is
available, the frozen weighted maximum estimate gives exact vanishing
at the root through its `root_zero` field. This factors the
preliminary-to-vanishing step so the remaining work is exactly the
preliminary estimate itself.
-/
namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Exact root vanishing from preliminary decay via the frozen weighted estimate. -/
theorem root_value_zero_of_preliminary {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) (S : CoupledSourceEnvelope G)
    (B : CoupledProxyFamily G) (growth : CoupledProxyGrowth G B)
    (ratios : CoupledSourceRatios G B) (L : CoupledLeftColumns G B growth)
    (preliminary : PreliminaryCoupledDecay G B) (root : p.val = 0)
    (i : ι) (z : ℂ) (hz : z ∈ B.domain i)
    (after_left : L.column i < z.re)
    (beyond_height : sSup (leftProxyHeights B i (L.column i)) < B.x i z) :
    B.value i z = 0 := by
  let W := (Blueprint.Packages.separation_weighted_maximum_proof G Q S B growth ratios L
    preliminary).some
  exact W.root_zero root i z hz after_left beyond_height

#print axioms root_value_zero_of_preliminary

end Hilbert16.ZeroTargets
