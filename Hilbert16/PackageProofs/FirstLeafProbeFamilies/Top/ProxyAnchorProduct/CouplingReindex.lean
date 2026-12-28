import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-!
# Reindexing actual coupled data

The same packets, supported sources and uniform numerical bounds remain
available under any index map, including duplicated copies of each test.
Source: 03-separation.tex:78–112,1335–1379.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Filter Hilbert16.Blueprint
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι κ : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

def probeCoupledReindex (G : CoupledFamily A E p ell) (index : κ → ι) :
    CoupledFamily (A.reindex index) (fun i => E (index i)) p ell where
  bounds := G.bounds.onSubfamily index
  packet := fun i sign => G.packet (index i) sign
  sourceCount := G.sourceCount
  sourcePrecision := G.sourcePrecision
  sourcePrecision_positive := G.sourcePrecision_positive
  commonBound := G.commonBound
  commonBound_positive := G.commonBound_positive
  source_count := fun i sign => G.source_count (index i) sign
  source_precision := fun i sign j => G.source_precision (index i) sign j
  source_prefactor := fun i sign j => G.source_prefactor (index i) sign j
  source_cost := fun i sign j => G.source_cost (index i) sign j
  join_precision := fun i sign => G.join_precision (index i) sign
  join_constant := fun i sign => G.join_constant (index i) sign

def probeFarReindex {G : CoupledFamily A E p ell}
    (H : CoupledFarThreshold G) (index : κ → ι) :
    CoupledFarThreshold (probeCoupledReindex G index) where
  threshold := H.threshold
  expressions := H.expressions
  packet_ready := fun i => H.packet_ready (index i)

def probeEnvelopeReindex {G : CoupledFamily A E p ell}
    (S : CoupledSourceEnvelope G) (index : κ → ι) :
    CoupledSourceEnvelope (probeCoupledReindex G index) where
  far := probeFarReindex S.far index
  costConstant := S.costConstant
  costConstant_positive := S.costConstant_positive
  amplitude := S.amplitude
  amplitude_positive := S.amplitude_positive
  double_exponential := fun i => S.double_exponential (index i)
  spare_cost := fun i => S.spare_cost (index i)

def probeControlReindex {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) (index : κ → ι) :
    CoupledQuantitativeControl (probeCoupledReindex G index) where
  far := probeFarReindex Q.far index
  raw_labels := Q.raw_labels
  retained_joins := Q.retained_joins
  normalizations := Q.normalizations
  zeroth := Q.zeroth
  first := Q.first
  polylogPower := Q.polylogPower
  bufferPower := Q.bufferPower
  polylog_bound := fun i => Q.polylog_bound (index i)
  buffer_bound := fun i => Q.buffer_bound (index i)
  sideWeight := Q.sideWeight
  side_weight_bound := fun i => Q.side_weight_bound (index i)
  leading_buffer := fun i => Q.leading_buffer (index i)
  epsilon := Q.epsilon
  epsilon_positive := Q.epsilon_positive
  epsilon_fixed := fun i => Q.epsilon_fixed (index i)
  second_order := fun i => Q.second_order (index i)
  taylor_order := Q.taylor_order
  widthPower := Q.widthPower
  room_widths := fun i => Q.room_widths (index i)
  marginConstant := Q.marginConstant
  marginConstant_positive := Q.marginConstant_positive
  side_margin := fun i => Q.side_margin (index i)
  collar_upper := fun hp i => Q.collar_upper hp (index i)
  collar_window := Q.collar_window
  domains_open := fun i => Q.domains_open (index i)
  value_overlap := fun i => Q.value_overlap (index i)
  rate_overlap := fun i => Q.rate_overlap (index i)
  central_overlap := fun hp i => Q.central_overlap hp (index i)
  source_owned := fun i => Q.source_owned (index i)
  cutoffLoss := Q.cutoffLoss
  join_cutoff_smooth := fun i => Q.join_cutoff_smooth (index i)
  join_cutoff_loss := fun i => Q.join_cutoff_loss (index i)
  clock_comparison := Q.clock_comparison
  gap_comparisons := Q.gap_comparisons
  forward_ready := fun hp H hH => by
    obtain ⟨T, hT⟩ := Q.forward_ready hp H hH
    exact ⟨T, fun i => hT (index i)⟩
  inner_proxies := fun hp => by
    obtain ⟨far, offset, hoffset, position, error, scale, logarithm, hscale, hlog, hlift,
      hscale_approx, hlog_approx⟩ := Q.inner_proxies hp
    exact {
      far := probeFarReindex far index,
      offset := offset,
      offset_nonnegative := hoffset,
      position := position,
      error := error,
      scale := fun i => scale (index i),
      logarithm := fun i => logarithm (index i),
      scale_holomorphic := fun i => hscale (index i),
      logarithm_holomorphic := fun i => hlog (index i),
      lifted_identity := fun i => hlift (index i),
      scale_approximation := fun i => hscale_approx (index i),
      logarithm_approximation := fun i => hlog_approx (index i) }

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
