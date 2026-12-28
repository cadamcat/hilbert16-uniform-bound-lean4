import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.SourceDomainRestriction
/-!
# Growth and source envelopes after restriction of source extensions

The coupled values and rates are unchanged. Restriction of source extensions
only removes active points, so the same constants and thresholds apply.
Source: 03-separation.tex:174–205,435–500,765–794,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Filter Hilbert16.Blueprint
open Hilbert16.PackageProofs.TerminalIsolation
open scoped Topology BigOperators
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- Restriction of source extensions preserves all raw growth data. -/
def leaf_growth_source_restriction {G : CoupledFamily A E p ell} (Gr : CoupledGrowth G) :
    CoupledGrowth (coupledFamilySourceRestriction G) where
  constant := Gr.constant
  constant_positive := Gr.constant_positive
  backstep := Gr.backstep
  backstep_nonnegative := Gr.backstep_nonnegative
  threshold := Gr.threshold
  threshold_expressions := Gr.threshold_expressions
  source_ready := Gr.source_ready
  growth := Gr.growth
  side_growth := Gr.side_growth
  safe_columns := Gr.safe_columns

/-- Restriction keeps the original envelope, including its spare half-cost. -/
def leaf_envelope_source_restriction {G : CoupledFamily A E p ell} (Env : CoupledSourceEnvelope G) :
    CoupledSourceEnvelope (coupledFamilySourceRestriction G) where
  far := coupledFarSourceRestriction Env.far
  costConstant := Env.costConstant
  costConstant_positive := Env.costConstant_positive
  amplitude := Env.amplitude
  amplitude_positive := Env.amplitude_positive
  double_exponential := fun i sign q z hz hr hn => Env.double_exponential i sign q z hz hr
    (sourceDomainRestriction_nonzero ((G.packet i sign).source q) _ hn)
  spare_cost := fun i sign q z hz hr hn => Env.spare_cost i sign q z hz hr
    (sourceDomainRestriction_nonzero ((G.packet i sign).source q) _ hn)

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
