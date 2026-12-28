import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.ProbeFamiliesData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-!
# Restricting a common coupling to its members

A one-member restriction retains the original packet functions, finite
source bounds, quantitative constants and thresholds. All estimates are
read from the same controlled family.
Source: 03-separation.tex:78–112,270–294,1211–1287,1335–1374.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The coupling of an exact family restricted to one member: the bounds are the family bounds
on the one-member subfamily, the packets are the member's, and the source budget and constants
are the family's.
Source: 03-separation.tex:78–112,270–294,1211–1287. -/
def probeCoupledMember {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    (G : CoupledFamily S.family S.evaluation p ell) (q : ℕ) :
    CoupledFamily (S.family.reindex (fun _ : Unit => q)) (fun _ => S.evaluation q) p ell where
  bounds := G.bounds.onSubfamily (fun _ : Unit => q)
  packet := fun _ sign => G.packet q sign
  sourceCount := G.sourceCount
  sourcePrecision := G.sourcePrecision
  sourcePrecision_positive := G.sourcePrecision_positive
  commonBound := G.commonBound
  commonBound_positive := G.commonBound_positive
  source_count := fun _ sign => G.source_count q sign
  source_precision := fun _ sign i => G.source_precision q sign i
  source_prefactor := fun _ sign i => G.source_prefactor q sign i
  source_cost := fun _ sign i => G.source_cost q sign i
  join_precision := fun _ sign => G.join_precision q sign
  join_constant := fun _ sign => G.join_constant q sign

/-- A far threshold of the family coupling restricted to one member: the same threshold, whose
expressions and readiness clauses are read on that member's test.
Source: 03-separation.tex:78–112,1211–1287. -/
def probeFarMember {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {G : CoupledFamily S.family S.evaluation p ell} (Fr : CoupledFarThreshold G) (q : ℕ) :
    CoupledFarThreshold (probeCoupledMember G q) where
  threshold := Fr.threshold
  expressions := Fr.expressions
  packet_ready := fun _ => Fr.packet_ready q

/-- The raw growth of the family coupling restricted to one member: the same constants and threshold,
every clause read on that member.
Source: 03-separation.tex:78–112,435–500,1211–1287. -/
def probeGrowthMember {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {G : CoupledFamily S.family S.evaluation p ell} (Gr : CoupledGrowth G) (q : ℕ) :
    CoupledGrowth (probeCoupledMember G q) where
  constant := Gr.constant
  constant_positive := Gr.constant_positive
  backstep := Gr.backstep
  backstep_nonnegative := Gr.backstep_nonnegative
  threshold := Gr.threshold
  threshold_expressions := Gr.threshold_expressions
  source_ready := fun _ => Gr.source_ready q
  growth := fun _ => Gr.growth q
  side_growth := fun _ => Gr.side_growth q
  safe_columns := fun _ => Gr.safe_columns q

/-- The source envelope of the family coupling restricted to one member.
Source: 03-separation.tex:78–112,769–777,1211–1287,1357–1374. -/
def probeEnvelopeMember {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {G : CoupledFamily S.family S.evaluation p ell} (Env : CoupledSourceEnvelope G) (q : ℕ) :
    CoupledSourceEnvelope (probeCoupledMember G q) where
  far := probeFarMember Env.far q
  costConstant := Env.costConstant
  costConstant_positive := Env.costConstant_positive
  amplitude := Env.amplitude
  amplitude_positive := Env.amplitude_positive
  double_exponential := fun _ => Env.double_exponential q
  spare_cost := fun _ => Env.spare_cost q

/-- The quantitative control of the family coupling restricted to one member: every field is the
member's copy (far threshold, request clauses, geometry and room constants, overlaps, cutoff
losses, comparisons); the forward readiness of the one-member family is the family's common
onset at that member, and the inner proxies are restricted index by index, keeping their own
far threshold.
Source: 03-separation.tex:91–112,270–294,1211–1287,1335–1354. -/
def probeControlMember {D : PacketData C} {R : PacketRequest m n k b}
    {p : Fin m} {ell : Space m} {S : SelectedHistoryFamily D.availability D.uniform_forward_anchors.rateConstant R}
    {G : CoupledFamily S.family S.evaluation p ell} (Q : CoupledQuantitativeControl G)
    (q : ℕ) : CoupledQuantitativeControl (probeCoupledMember G q) where
  far := probeFarMember Q.far q
  raw_labels := Q.raw_labels
  retained_joins := Q.retained_joins
  normalizations := Q.normalizations
  zeroth := Q.zeroth
  first := Q.first
  polylogPower := Q.polylogPower
  bufferPower := Q.bufferPower
  polylog_bound := fun _ => Q.polylog_bound q
  buffer_bound := fun _ => Q.buffer_bound q
  sideWeight := Q.sideWeight
  side_weight_bound := fun _ => Q.side_weight_bound q
  leading_buffer := fun _ => Q.leading_buffer q
  epsilon := Q.epsilon
  epsilon_positive := Q.epsilon_positive
  epsilon_fixed := fun _ => Q.epsilon_fixed q
  second_order := fun _ => Q.second_order q
  taylor_order := Q.taylor_order
  widthPower := Q.widthPower
  room_widths := fun _ => Q.room_widths q
  marginConstant := Q.marginConstant
  marginConstant_positive := Q.marginConstant_positive
  side_margin := fun _ => Q.side_margin q
  collar_upper := fun hp _ => Q.collar_upper hp q
  collar_window := Q.collar_window
  domains_open := fun _ => Q.domains_open q
  value_overlap := fun _ => Q.value_overlap q
  rate_overlap := fun _ => Q.rate_overlap q
  central_overlap := fun hp _ => Q.central_overlap hp q
  source_owned := fun _ => Q.source_owned q
  cutoffLoss := Q.cutoffLoss
  join_cutoff_smooth := fun _ => Q.join_cutoff_smooth q
  join_cutoff_loss := fun _ => Q.join_cutoff_loss q
  clock_comparison := Q.clock_comparison
  gap_comparisons := Q.gap_comparisons
  forward_ready := fun hp H hH => by
    obtain ⟨T, hT⟩ := Q.forward_ready hp H hH
    exact ⟨T, fun _ => hT q⟩
  inner_proxies := fun hp => by
    obtain ⟨far, offset, hoffset, position, error, scale, logarithm, hscale, hlog, hlift,
      hscale_approx, hlog_approx⟩ := Q.inner_proxies hp
    exact {
      far := probeFarMember far q,
      offset := offset,
      offset_nonnegative := hoffset,
      position := position,
      error := error,
      scale := fun _ => scale q,
      logarithm := fun _ => logarithm q,
      scale_holomorphic := fun _ => hscale q,
      logarithm_holomorphic := fun _ => hlog q,
      lifted_identity := fun _ => hlift q,
      scale_approximation := fun _ => hscale_approx q,
      logarithm_approximation := fun _ => hlog_approx q }

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
