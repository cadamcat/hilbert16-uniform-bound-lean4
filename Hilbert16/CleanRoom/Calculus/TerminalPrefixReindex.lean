import Hilbert16.Blueprint.FlagCalculus.ZeroTrees
import Hilbert16.CleanRoom.Calculus.TerminalRecouplingClock
import Hilbert16.RootTargets.RootReindex
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
/-! # Cofinal restriction of a uniform coupled prefix -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Hilbert16.Blueprint Hilbert16.Separation Hilbert16.RootTargets
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Restrict the quantitative control, keeping the same thresholds and proxies. -/
def reindexCoupledControl (Q : CoupledQuantitativeControl G) (index : κ → ι) :
    CoupledQuantitativeControl (reindexCoupled G index) where
  far := reindexFar Q.far index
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
      far := reindexFar far index,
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

variable {D : PacketData C}

end Hilbert16.CleanRoom
