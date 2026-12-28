import Hilbert16.Blueprint.Controls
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
Zero subtrees: moved left columns of an isolated child.

Mathematical names only. The weighted estimate of an isolated child needs a
fixed safe left column of its coupling. It is placed on a copy of the child's
one-member family at a later working anchor and a larger backstep, with the
same path, ordinary input, angular geometry, functions and thresholds. The
window collects the choices of that anchor and backstep; the copy records
the transported coupling, proxies and growth.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256.
-/

noncomputable section

namespace Hilbert16.ZeroTargets

open Set Hilbert16.Blueprint

/-- The same test at a later working anchor and a larger backstep. -/
def movedTest {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (B : ℝ) (hle : R.backstep ≤ B) (a : ℝ)
    (ha : T.workingAnchor ≤ a) (hord : T.ordinary.start ≤ a - B)
    (hpath : T.path.start ≤ a - B)
    (hgeo : T.workingAnchor - R.backstep = a - B) :
    PacketTest F n b (R.withBackstep B hle) where
  path := T.path
  ordinary := T.ordinary
  workingAnchor := a
  working_anchor_after_tuning := T.working_anchor_after_tuning.trans ha
  geometry := T.geometry
  geometry_order := T.geometry_order
  side_weight_guard := T.side_weight_guard
  join_epsilon_guard := T.join_epsilon_guard
  full_ordinary_range := fun sign j z hz hf =>
    T.full_ordinary_range sign j z hz (by rw [hgeo]; exact hf)
  backstep_room := hord
  path_backstep := hpath
  geometry_backstep := T.geometry_backstep.trans hgeo

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}
  {p : Fin m} {ell : Space m} {G : SelectedCoupledPrefix V p ell} {c : ℝ}
  {earlier : EarlierChildrenUpgraded G c} {hp : p.val + 1 < m}

/-- An admissible later working anchor `a` and backstep `B` for the moved left
columns, given proxies and a growth bound of the child's coupling: the backstep
contains the safe search interval and the factor-four reference gap, and every
start, readiness, barrier and frontier condition of the left columns holds from
`a - B` on. Source: 03-separation.tex:461,799–817 (a fixed safe left column in a
fixed backstep), 106–112 (later starts on the same path). -/
structure MovedChildWindow (I : ChildIsolation G c earlier hp)
    (B₀ : CoupledProxyFamily I.next.coupled) (g₀ : CoupledProxyGrowth I.next.coupled B₀)
    (B a : ℝ) : Prop where
  backstep_le : I.next.request.backstep ≤ B
  width : I.next.request.safeIntervalLength + I.next.test.geometry.constant * Real.log 4 + 1 ≤ B
  anchor_le : I.next.test.workingAnchor + B ≤ a
  ordinary_start : I.next.test.ordinary.start ≤ a - B
  path_start : I.next.test.path.start ≤ a - B
  room_start : ∀ sign j, (I.next.test.geometry.room sign j).start < a - B
  narrowing_start : (B₀.narrowing ()).geometry.commonStart < a - B
  growth_start : I.next.test.geometry.commonStart + g₀.backstep ≤ a - B
  ready : ∀ u, a - B - 1 ≤ u → g₀.far.threshold.Ready I.next.test.path u
  regular : ∀ left, a - B ≤ left →
    DiffContOnCl ℂ (B₀.barrier ()) (B₀.domain () ∩ {w : ℂ | left < w.re})
  frontier_clean : ∀ col, a - B ≤ col →
    ∀ z ∈ frontier (B₀.domain () ∩ {w : ℂ | col < w.re}), z.re = col ∨ B₀.x () z = 0

/-- The child's coupling, proxies and growth transported to the moved test at
anchor `a` with search width `B`. The copy retains the original cut and the same path, ordinary input and geometry, the
same proxy domain and barrier, and the same growth threshold and backstep. The
preliminary decay transports forward and the upgrade back.
Source: 03-separation.tex:106–112,1243–1256. -/
structure MovedChildCopy (I : ChildIsolation G c earlier hp)
    (B₀ : CoupledProxyFamily I.next.coupled) (g₀ : CoupledProxyGrowth I.next.coupled B₀)
    (B a : ℝ) where
  backstep : ℝ
  backstep_le : I.next.request.backstep ≤ backstep
  family : ControlledPacketTests F b (I.next.request.withBackstep backstep backstep_le) Unit
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  path : (family.test ()).path = I.next.test.path
  ordinary : (family.test ()).ordinary = I.next.test.ordinary
  geometry : HEq (family.test ()).geometry I.next.test.geometry
  anchor : (family.test ()).workingAnchor = a
  coupled : CoupledFamily family evaluation ⟨p.val + 1, hp⟩ (Function.update ell p c)
  control : CoupledQuantitativeControl coupled
  proxies : CoupledProxyFamily coupled
  growth : CoupledProxyGrowth coupled proxies
  domain_eq : proxies.domain () = B₀.domain ()
  barrier_eq : proxies.barrier () = B₀.barrier ()
  narrowing_start : (proxies.narrowing ()).geometry.commonStart =
    (B₀.narrowing ()).geometry.commonStart
  growth_threshold : growth.far.threshold = g₀.far.threshold
  growth_backstep : growth.backstep = g₀.backstep
  prelim : (∀ B' : CoupledProxyFamily I.next.coupled,
      PreliminaryCoupledDecay I.next.coupled B') → PreliminaryCoupledDecay coupled proxies
  upgrade_back : PrecedingTransitionUpgrade coupled proxies →
    ∃ B' : CoupledProxyFamily I.next.coupled,
      Nonempty (PrecedingTransitionUpgrade I.next.coupled B')

end Hilbert16.ZeroTargets
