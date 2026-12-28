import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.Paths
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagCalculus.WeightedMaximum.Part1
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Blueprint.FlagGeometry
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
# Shifted copies of a coupled family (region-local, not frozen)

The weighted estimate of a coupled family needs fixed safe left columns inside one fixed backstep of the
working anchors. For a family they are placed on a copy of the family on the same paths, ordinary inputs
and geometries, with every working anchor moved by one common shift `ρ` and one larger backstep `Bk`
(the family-level twin of ZeroTargets/MovedChildWindow.lean, which moves one test). The window records
the choices; the copy records the transported coupling, control, proxies and growth. Because the shift
is common, an upgrade of the copy with anchor margin `μ` is an upgrade of the original family with the
common margin `μ + ρ`.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1380–1392.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- An admissible common anchor shift `ρ` and backstep `Bk` for the left columns of a coupled family
with proxies `B₀` and growth `g₀`: the backstep contains every member's safe search interval and
factor-four reference gap, and every start, readiness, barrier and frontier condition of the left
columns holds from `w_i + ρ − Bk` on, where `w_i` is the member's working anchor. The factor-four gap
reads a lower rate bound `referenceLog ≤ c * rate` after the common start, whose constant may be fixed
before the family: the rate constant of the certified families of a datum (`SelectedHistoryFamily.rate`,
PacketData.lean:1289, at `UniformForwardAnchorProduction.rateConstant`, PacketData.lean:2066), the
common lower bound `f_p' ≥ c f_p` of the source, `c = 1/2` for the constructed paths (02-flags.tex:501–508).
Source: 03-separation.tex:461,799–817 (fixed safe columns in a fixed backstep), 106–112 (later starts
on the same paths), 1380–1392 (one fixed backstep for the family); 02-flags.tex:501–508. -/
structure CoupledShiftWindow (G : CoupledFamily A E p ell) (B₀ : CoupledProxyFamily G)
    (g₀ : CoupledProxyGrowth G B₀) (Bk ρ : ℝ) : Prop where
  backstep_le : R.backstep ≤ Bk
  width : ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧
    (∀ i (u : ℝ), (A.test i).geometry.commonStart < u →
      (A.test i).path.referenceLog p u ≤ c i * (A.test i).path.rate p u) ∧
    ∀ i, R.safeIntervalLength + c i * Real.log 4 + 1 ≤ Bk
  shift_le : Bk ≤ ρ
  ordinary_start : ∀ i, (A.test i).ordinary.start ≤ (A.test i).workingAnchor + ρ - Bk
  path_start : ∀ i, (A.test i).path.start ≤ (A.test i).workingAnchor + ρ - Bk
  room_start : ∀ i sign j,
    ((A.test i).geometry.room sign j).start < (A.test i).workingAnchor + ρ - Bk
  narrowing_start : ∀ i,
    (B₀.narrowing i).geometry.commonStart < (A.test i).workingAnchor + ρ - Bk
  growth_start : ∀ i,
    (A.test i).geometry.commonStart + g₀.backstep ≤ (A.test i).workingAnchor + ρ - Bk
  ready : ∀ i u, (A.test i).workingAnchor + ρ - Bk - 1 ≤ u →
    g₀.far.threshold.Ready (A.test i).path u
  regular : ∀ i left, (A.test i).workingAnchor + ρ - Bk ≤ left →
    DiffContOnCl ℂ (B₀.barrier i) (B₀.domain i ∩ {w : ℂ | left < w.re})
  frontier_clean : ∀ i col, (A.test i).workingAnchor + ρ - Bk ≤ col →
    ∀ z ∈ frontier (B₀.domain i ∩ {w : ℂ | col < w.re}), z.re = col ∨ B₀.x i z = 0

/-- The coupling, control, proxies and growth of a family transported to its shifted copy at the
working anchors `w_i + ρ` with search width `Bk`. The copy retains the original cut and the same paths, ordinary inputs and geometries, the same
proxy domains and barriers, and the same growth threshold and backstep. Preliminary decay transports
forward and upgrades back. Source: 03-separation.tex:106–112,1243–1256. -/
structure CoupledShiftCopy (G : CoupledFamily A E p ell) (B₀ : CoupledProxyFamily G)
    (g₀ : CoupledProxyGrowth G B₀) (Bk ρ : ℝ) where
  backstep : ℝ
  backstep_le : R.backstep ≤ backstep
  family : ControlledPacketTests F b (R.withBackstep backstep backstep_le) ι
  evaluation : ∀ i, PacketEvaluation C (family.test i)
  path : ∀ i, (family.test i).path = (A.test i).path
  ordinary : ∀ i, (family.test i).ordinary = (A.test i).ordinary
  geometry : ∀ i, HEq (family.test i).geometry (A.test i).geometry
  anchor : ∀ i, (family.test i).workingAnchor = (A.test i).workingAnchor + ρ
  coupled : CoupledFamily family evaluation p ell
  control : CoupledQuantitativeControl coupled
  proxies : CoupledProxyFamily coupled
  growth : CoupledProxyGrowth coupled proxies
  domain_eq : ∀ i, proxies.domain i = B₀.domain i
  barrier_eq : ∀ i, proxies.barrier i = B₀.barrier i
  narrowing_start : ∀ i,
    (proxies.narrowing i).geometry.commonStart = (B₀.narrowing i).geometry.commonStart
  growth_threshold : growth.far.threshold = g₀.far.threshold
  growth_backstep : growth.backstep = g₀.backstep
  prelim : PreliminaryCoupledDecay G B₀ → PreliminaryCoupledDecay coupled proxies
  upgrade_back : PrecedingTransitionUpgrade coupled proxies →
    Nonempty (PrecedingTransitionUpgrade G B₀)

end Hilbert16.Separation
