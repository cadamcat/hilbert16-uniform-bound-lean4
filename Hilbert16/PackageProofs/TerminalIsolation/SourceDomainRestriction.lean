import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Restricting coupled defects to their actual domains

The coupled values, rates and finite cost data are preserved. The sources
are set to zero outside the domain on which their sum is the actual defect.
Source: 03-separation.tex:174–205,270–294,1065–1116,1226–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.TerminalIsolation
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b}

/-- Restriction by zero preserves the complete original source estimate. -/
noncomputable def sourceDomainRestriction {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (Ω : Set ℂ) : PacketSource E sign j H := by
  classical
  let value := fun z => if z ∈ Ω then s.value z else 0
  have hold : ∀ z, value z ≠ 0 → s.value z ≠ 0 := by
    intro z hz hzero
    exact hz (by simp [value, hzero])
  refine { s with
    value := value
    support := fun z hz => s.support (hold z hz)
    cost_comparison := fun z hz hready hnz => s.cost_comparison z hz hready (hold z hnz)
    cost_positive := fun z hz hready hnz => s.cost_positive z hz hready (hold z hnz)
    estimate := ?_ }
  intro z hz hready
  by_cases hΩ : z ∈ Ω
  · simpa only [value, if_pos hΩ] using s.estimate z hz hready
  · simp only [value, if_neg hΩ, norm_zero]
    exact mul_nonneg s.prefactor_positive.le (Real.exp_pos _).le

/-- An active restricted source was already active before restriction. -/
theorem sourceDomainRestriction_nonzero {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {j : Fin m} {H : RateThreshold m}
    (s : PacketSource E sign j H) (Ω : Set ℂ) {z : ℂ}
    (hnz : (sourceDomainRestriction s Ω).value z ≠ 0) : s.value z ≠ 0 := by
  classical
  intro hz
  exact hnz (by simp [sourceDomainRestriction, hz])

/-- The original coupled packet with only its source extensions restricted. -/
noncomputable def coupledPacketSourceRestriction {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {sign : Bool} {p : Fin m} {ell : Space m} {H : RateThreshold m}
    (P : CoupledPacket E sign p ell H) : CoupledPacket E sign p ell H := by
  classical
  refine { P with
    source := fun q => sourceDomainRestriction (P.source q) (coupledDomain T.geometry sign p)
    source_in_band := ?_
    source_stops_at_join := ?_
    exact_defect := ?_ }
  · intro q z hz
    exact P.source_in_band q
      (sourceDomainRestriction_nonzero (P.source q) _ hz)
  · intro q z hz hq
    exact P.source_stops_at_join q z
      (sourceDomainRestriction_nonzero (P.source q) _ hz) hq
  · intro z hz hready
    rw [P.exact_defect z hz hready]
    apply Finset.sum_congr rfl
    intro q _
    simp only [sourceDomainRestriction, if_pos hz]

variable {ι : Type} {A : ControlledPacketTests F b R ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- The same uniform family, source indices and quantitative costs. -/
noncomputable def coupledFamilySourceRestriction (G : CoupledFamily A E p ell) :
    CoupledFamily A E p ell :=
  { G with packet := fun i sign => coupledPacketSourceRestriction (G.packet i sign) }

/-- The original numerical readiness threshold is unchanged. -/
noncomputable def coupledFarSourceRestriction {G : CoupledFamily A E p ell}
    (far : CoupledFarThreshold G) : CoupledFarThreshold (coupledFamilySourceRestriction G) where
  threshold := far.threshold
  expressions := far.expressions
  packet_ready := far.packet_ready

/-- The same holomorphic inner scales and logarithms retain every approximation. -/
noncomputable def coupledProxiesSourceRestriction {G : CoupledFamily A E p ell}
    (P : CoupledInnerProxies G) : CoupledInnerProxies (coupledFamilySourceRestriction G) where
  far := coupledFarSourceRestriction P.far
  offset := P.offset
  offset_nonnegative := P.offset_nonnegative
  position := P.position
  error := P.error
  scale := P.scale
  logarithm := P.logarithm
  scale_holomorphic := P.scale_holomorphic
  logarithm_holomorphic := P.logarithm_holomorphic
  lifted_identity := P.lifted_identity
  scale_approximation := P.scale_approximation
  logarithm_approximation := P.logarithm_approximation

/-- Quantitative control survives source restriction with identical path data. -/
noncomputable def coupledControlSourceRestriction {G : CoupledFamily A E p ell}
    (Q : CoupledQuantitativeControl G) :
    CoupledQuantitativeControl (coupledFamilySourceRestriction G) where
  far := coupledFarSourceRestriction Q.far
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
  source_owned := by
    intro i sign q z hq hz hnz
    exact Q.source_owned i sign q z hq hz
      (sourceDomainRestriction_nonzero ((G.packet i sign).source q) _ hnz)
  cutoffLoss := Q.cutoffLoss
  join_cutoff_smooth := Q.join_cutoff_smooth
  join_cutoff_loss := Q.join_cutoff_loss
  clock_comparison := Q.clock_comparison
  gap_comparisons := Q.gap_comparisons
  forward_ready := Q.forward_ready
  inner_proxies := fun hp => coupledProxiesSourceRestriction (Q.inner_proxies hp)

variable {D : PacketData C} {V : PacketPathSupply C D}

/-- The actual selected history and every request remain literally the same. -/
noncomputable def selectedPrefixSourceRestriction (G : SelectedCoupledPrefix V p ell) :
    SelectedCoupledPrefix V p ell where
  history := G.history
  coupled := coupledFamilySourceRestriction G.coupled
  control := coupledControlSourceRestriction G.control
  no_later_joins := G.no_later_joins

end Hilbert16.PackageProofs.TerminalIsolation
