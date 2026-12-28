import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.InnerProxyData
/-!
# A quantitative control from its inner-proxy inputs

The inner-proxy inputs of a coupling together with its inner proxies are a
quantitative control: the inputs are every other field.
Source: 03-separation.tex:91–112, 321–433.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- The quantitative control with the given inputs and inner proxies. -/
def CoupledQuantitativeControl.ofInputs {G : CoupledFamily A E p ell} (I : InnerProxyInputs G)
    (proxies : 0 < p.val → CoupledInnerProxies G) : CoupledQuantitativeControl G where
  far := I.far
  raw_labels := I.raw_labels
  retained_joins := I.retained_joins
  normalizations := I.normalizations
  zeroth := I.zeroth
  first := I.first
  polylogPower := I.polylogPower
  bufferPower := I.bufferPower
  polylog_bound := I.polylog_bound
  buffer_bound := I.buffer_bound
  sideWeight := I.sideWeight
  side_weight_bound := I.side_weight_bound
  leading_buffer := I.leading_buffer
  epsilon := I.epsilon
  epsilon_positive := I.epsilon_positive
  epsilon_fixed := I.epsilon_fixed
  second_order := I.second_order
  taylor_order := I.taylor_order
  widthPower := I.widthPower
  room_widths := I.room_widths
  marginConstant := I.marginConstant
  marginConstant_positive := I.marginConstant_positive
  side_margin := I.side_margin
  collar_upper := I.collar_upper
  collar_window := I.collar_window
  domains_open := I.domains_open
  value_overlap := I.value_overlap
  rate_overlap := I.rate_overlap
  central_overlap := I.central_overlap
  source_owned := I.source_owned
  cutoffLoss := I.cutoffLoss
  join_cutoff_smooth := I.join_cutoff_smooth
  join_cutoff_loss := I.join_cutoff_loss
  clock_comparison := I.clock_comparison
  gap_comparisons := I.gap_comparisons
  forward_ready := I.forward_ready
  inner_proxies := proxies

/-- The inputs of the assembled control are the given ones. -/
theorem CoupledQuantitativeControl.ofInputs_innerProxyInputs {G : CoupledFamily A E p ell}
    (I : InnerProxyInputs G) (proxies : 0 < p.val → CoupledInnerProxies G) :
    CoupledQuantitativeControl.innerProxyInputs (CoupledQuantitativeControl.ofInputs I proxies) = I :=
  rfl

end Hilbert16.Separation
