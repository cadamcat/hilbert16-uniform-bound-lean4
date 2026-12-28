import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafIsolation.Top.Transport.Moved
/-!
# Quantitative controls of a coupling at a later working anchor

Only the working anchor and available backstep change.
Source: 03-separation.tex:106–112,799–817,1243–1256.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafIsolation.Backstep

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {A : ControlledPacketTests F b R Unit} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} (G : CoupledFamily A E p ell)
  (B : ℝ) (hle : R.backstep ≤ B) (a : ℝ)
  (ha : ∀ i, (A.test i).workingAnchor ≤ a)
  (hord : ∀ i, (A.test i).ordinary.start ≤ a - B)
  (hpath : ∀ i, (A.test i).path.start ≤ a - B)
  (hgeo : ∀ i, (A.test i).workingAnchor - R.backstep = a - B)

noncomputable def movedControl (Q : CoupledQuantitativeControl G) :
    CoupledQuantitativeControl (movedCoupled B hle a ha hord hpath hgeo G) where
  far := {
    threshold := Q.far.threshold
    expressions := Q.far.expressions
    packet_ready := Q.far.packet_ready }
  raw_labels := Q.raw_labels
  retained_joins := Q.retained_joins
  normalizations := Q.normalizations
  zeroth := Q.zeroth
  first := Q.first
  polylogPower := Q.polylogPower
  bufferPower := Q.bufferPower
  polylog_bound := Q.polylog_bound
  buffer_bound := Q.buffer_bound
  sideWeight := Q.sideWeight
  side_weight_bound := Q.side_weight_bound
  leading_buffer := Q.leading_buffer
  epsilon := Q.epsilon
  epsilon_positive := Q.epsilon_positive
  epsilon_fixed := Q.epsilon_fixed
  second_order := Q.second_order
  taylor_order := Q.taylor_order
  widthPower := Q.widthPower
  room_widths := Q.room_widths
  marginConstant := Q.marginConstant
  marginConstant_positive := Q.marginConstant_positive
  side_margin := Q.side_margin
  collar_upper := Q.collar_upper
  collar_window := Q.collar_window
  domains_open := Q.domains_open
  value_overlap := Q.value_overlap
  rate_overlap := Q.rate_overlap
  central_overlap := Q.central_overlap
  source_owned := Q.source_owned
  cutoffLoss := Q.cutoffLoss
  join_cutoff_smooth := Q.join_cutoff_smooth
  join_cutoff_loss := Q.join_cutoff_loss
  clock_comparison := Q.clock_comparison
  gap_comparisons := Q.gap_comparisons
  forward_ready := Q.forward_ready
  inner_proxies := by
    intro hpos
    let P := Q.inner_proxies hpos
    have hs (i : Unit) : (A.test i).workingAnchor - R.backstep + P.offset ≤ a - B + P.offset :=
      add_le_add (hgeo i).le le_rfl
    exact {
      far := {
        threshold := P.far.threshold
        expressions := P.far.expressions
        packet_ready := P.far.packet_ready }
      offset := P.offset
      offset_nonnegative := P.offset_nonnegative
      position := P.position
      error := P.error
      scale := P.scale
      logarithm := P.logarithm
      scale_holomorphic := fun i q l hq hl =>
        (P.scale_holomorphic i q l hq hl).mono fun _ hz =>
          ⟨hz.1, lt_of_le_of_lt (hs i) hz.2.1, hz.2.2⟩
      logarithm_holomorphic := fun i q hq =>
        (P.logarithm_holomorphic i q hq).mono fun _ hz =>
          ⟨hz.1, lt_of_le_of_lt (hs i) hz.2.1, hz.2.2⟩
      lifted_identity := fun i q z hq hz hu =>
        P.lifted_identity i q z hq hz ⟨lt_of_le_of_lt (hs i) hu.1, hu.2⟩
      scale_approximation := P.scale_approximation
      logarithm_approximation := P.logarithm_approximation }

end Hilbert16.PackageProofs.FirstLeafIsolation.Backstep
