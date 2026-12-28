import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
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
import Hilbert16.Separation.SourceRatiosPackage
import Hilbert16.ZeroTargets.AnalyticDepth
import Hilbert16.ZeroTargets.ChildUpgrade
import Hilbert16.ZeroTargets.ChildZero
import Hilbert16.ZeroTargets.EarlierFold
import Hilbert16.ZeroTargets.SubtreePrelim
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

/-- All earlier siblings are passed given per-child constructors. -/
noncomputable def finiteSiblingPass {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {a : ℝ} {hp : p.val + 1 < m}
    (zeroTop : CoupledSubtreeZero C p ell)
    (isolate : ∀ (c : ℝ) (_hmem : c ∈ earlierChildSet C p ell a)
      (earlierC : EarlierChildrenUpgraded G c), ChildIsolation G c earlierC hp)
    (getL : ∀ (c : ℝ) (_hmem : c ∈ earlierChildSet C p ell a)
      (earlierC : EarlierChildrenUpgraded G c)
      (I : ChildIsolation G c earlierC hp) (B' : CoupledProxyFamily I.next.coupled)
      (growth' : CoupledProxyGrowth I.next.coupled B'),
      CoupledLeftColumns I.next.coupled B' growth')
    (getPrelim : ∀ (c : ℝ) (_hmem : c ∈ earlierChildSet C p ell a)
      (earlierC : EarlierChildrenUpgraded G c)
      (I : ChildIsolation G c earlierC hp) (B' : CoupledProxyFamily I.next.coupled),
      PreliminaryCoupledDecay I.next.coupled B')
    (getTransport : ∀ (c : ℝ) (_hmem : c ∈ earlierChildSet C p ell a)
      (earlierC : EarlierChildrenUpgraded G c)
      (I : ChildIsolation G c earlierC hp) (B' : CoupledProxyFamily I.next.coupled),
      PrecedingTransitionUpgrade I.next.coupled B' → EarlierChildUpgrade G c) :
    EarlierChildrenUpgraded G a := by
  apply earlierUpgrades_of_step
  intro c hmem below
  have earlierC : EarlierChildrenUpgraded G c := fun c' hc' =>
    below c' ⟨hc'.1, Set.mem_Iio.mpr (lt_trans hc'.2 (Set.mem_Iio.mp hmem.2))⟩ hc'.2
  have hI := isolate c hmem earlierC
  have S' : CoupledSourceEnvelope hI.next.coupled :=
    (Blueprint.Packages.separation_source_envelope_proof hI.next.coupled
      hI.next.control).some
  have B' : CoupledProxyFamily hI.next.coupled :=
    (Blueprint.coupled_holomorphic_proxies_proof hI.next.coupled
      hI.next.control S').some
  have hgN := Blueprint.coupled_growth_propagation_proof hI.next.coupled
    hI.next.control B'
  have growth' : CoupledProxyGrowth hI.next.coupled B' := hgN.2.some
  have ratios' : CoupledSourceRatios hI.next.coupled B' :=
    (Blueprint.Packages.separation_source_ratios_proof hI.next.coupled
      hI.next.control S' B' growth').some
  have L' := getL c hmem earlierC hI B' growth'
  have prelim := getPrelim c hmem earlierC hI B'
  have zeroC := childZero_of_subtreeZero zeroTop c
  exact childUpgrade_of_isolation hI growth' ratios' L' prelim zeroC
    (getTransport c hmem earlierC hI B')

#print axioms finiteSiblingPass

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

#print axioms siblingPrelim_of_depthIH

end Hilbert16.ZeroTargets
