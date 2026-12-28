import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.BoundedSlopeSuppression.BoundedWeights
import Hilbert16.PackageProofs.BoundedSlopeSuppression.QuarterWeights
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.LargeSlopeCentral.ExponentialGap
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.PackageProofs.SourceRatios.BoundedMechanisms
import Hilbert16.PackageProofs.SourceRatios.CutoffGtEscape
import Hilbert16.PackageProofs.SourceRatios.EscapeExponential
import Hilbert16.PackageProofs.SourceRatios.LargeMechanisms
import Hilbert16.PackageProofs.SourceRatios.TargetComparisons
import Hilbert16.PackageProofs.WeightedMaximum.FinalBounds
import Hilbert16.PackageProofs.WeightedMaximum.FixedCutMaximum
import Hilbert16.PackageProofs.WideRectangleUpgrade.TransitionParameters

/-!
# `MovedChildColumns`

One declaration of `Hilbert16.ZeroTargets.ChildColumns`, in its own module.
-/

namespace Hilbert16.ZeroTargets

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

/-- Left columns of an isolated child on a copy of its one-member family at a
later working anchor and a larger backstep: the same path, ordinary input,
angular geometry, functions, joins and thresholds. The weighted estimate uses
only a fixed safe left column of the fixed coupling, and the resulting upgrade
transfers back to the child's own state with a larger anchor margin.
Source: 03-separation.tex:106–112 (the same path, farther starts), 799–817 (a
fixed safe left column), 1243–1256 (the child's preliminary estimates give its
upgrade). -/
structure MovedChildColumns {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {D : PacketData C}
    {V : PacketPathSupply C D} {p : Fin m} {ell : Space m}
    {G : SelectedCoupledPrefix V p ell} {c : ℝ}
    {earlier : EarlierChildrenUpgraded G c} {hp : p.val + 1 < m}
    (I : ChildIsolation G c earlier hp) where
  backstep : ℝ
  backstep_le : I.next.request.backstep ≤ backstep
  family : ControlledPacketTests F b (I.next.request.withBackstep backstep backstep_le) Unit
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  path : (family.test ()).path = I.next.test.path
  anchor : I.next.test.workingAnchor ≤ (family.test ()).workingAnchor
  coupled : CoupledFamily family evaluation ⟨p.val + 1, hp⟩ (Function.update ell p c)
  control : CoupledQuantitativeControl coupled
  proxies : CoupledProxyFamily coupled
  growth : CoupledProxyGrowth coupled proxies
  columns : CoupledLeftColumns coupled proxies growth
  prelim : (∀ B : CoupledProxyFamily I.next.coupled,
      PreliminaryCoupledDecay I.next.coupled B) → PreliminaryCoupledDecay coupled proxies
  upgrade_back : PrecedingTransitionUpgrade coupled proxies →
    ∃ B : CoupledProxyFamily I.next.coupled,
      Nonempty (PrecedingTransitionUpgrade I.next.coupled B)
