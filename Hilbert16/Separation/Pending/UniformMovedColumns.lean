import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.BackstepRequests
import Hilbert16.Blueprint.FlagCalculus.FreeRuleAvailability
import Hilbert16.Blueprint.FlagCalculus.Isolation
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
import Hilbert16.Separation.ControlledProxyFamilyPackage
import Hilbert16.Separation.Pending.ProxyCutFrontierCommon
import Hilbert16.Separation.Pending.ProxyRegularOfReady
import Hilbert16.Separation.Pending.UniformShiftWindow
import Hilbert16.Separation.ProxyNarrowingControls
import Hilbert16.Separation.ShiftedColumnsPackage
import Hilbert16.Separation.ShiftedCopies
import Hilbert16.Separation.SourceEnvelopePackage
import Hilbert16.Separation.UniformFamilies
import Hilbert16.ZeroTargets.AnalyticDepth
/-!
# Moved left columns of a uniform prefix family

A copy of the family on the same paths, at later working anchors and a larger backstep, with its
coupling, control, proxies, growth and safe left columns over `ℕ`; preliminary decay of the original
family transfers to the copy, and an upgrade of the copy returns to the original coupling.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1336–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Moved left columns of a uniform prefix family at a positive depth.
Source: 03-separation.tex:106–112,443–499,799–817,1243–1256,1336–1427. -/
theorem exists_uniform_moved_columns {D : PacketData C} {p : Fin m} {ell : Space m}
    (P : UniformPrefixFamily D p ell) (hp : 0 < p.val) :
    ∃ (R₁ : PacketRequest m n k b) (A : ControlledPacketTests F b R₁ ℕ)
      (E : ∀ q, PacketEvaluation C (A.test q)) (G : CoupledFamily A E p ell)
      (_ : CoupledQuantitativeControl G) (B : CoupledProxyFamily G)
      (growth : CoupledProxyGrowth G B) (_ : CoupledLeftColumns G B growth),
      (∀ q, (A.test q).path = (P.source.family.test q).path) ∧
      ((∀ B' : CoupledProxyFamily P.coupling.coupled, PreliminaryCoupledDecay P.coupling.coupled B') →
        PreliminaryCoupledDecay G B) ∧
      (PrecedingTransitionUpgrade G B → ∃ B' : CoupledProxyFamily P.coupling.coupled,
        ProxyNarrowingControls B' ∧
        (∃ K T : ℝ, ∀ q,
          (B'.narrowing q).geometry.commonStart ≤ max ((P.source.family.test q).workingAnchor + K) T) ∧
        Nonempty (PrecedingTransitionUpgrade P.coupling.coupled B')) := by
  obtain ⟨S⟩ := Packages.separation_source_envelope_proof P.coupling.coupled P.coupling.control
  obtain ⟨B₀, hB₀, hK₀⟩ := exists_controlled_coupled_proxy_family P.coupling.coupled P.coupling.control S
  have hK : ∃ K T : ℝ, ∀ q,
      (B₀.narrowing q).geometry.commonStart ≤ max ((P.source.family.test q).workingAnchor + K) T :=
    hK₀ hp
  obtain ⟨_, ⟨g₀⟩⟩ := coupled_growth_propagation_proof P.coupling.coupled P.coupling.control B₀
  obtain ⟨Bk, ρ, hw⟩ := exists_uniform_shift_window P B₀ g₀ hK
  obtain ⟨R₁, A₁, E₁, G₁, Q₁, B₁, growth₁, leftCol₁, hpath, hprelim, hupgrade⟩ :=
    exists_shifted_columns P.coupling.control hw
  refine ⟨R₁, A₁, E₁, G₁, Q₁, B₁, growth₁, leftCol₁, hpath, ?_, ?_⟩
  · intro hdecay
    exact hprelim (hdecay B₀)
  · intro hup
    exact ⟨B₀, hB₀, hK, hupgrade hup⟩

end Hilbert16.Separation
