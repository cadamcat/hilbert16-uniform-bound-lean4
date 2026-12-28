import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
import Hilbert16.FlagPaths.RealGood
import Hilbert16.FlagPaths.TaylorPoly
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.FullRoomWeakening
import Hilbert16.RequestRooms.AngularRooms
/-! # A controlled family with rate and gap comparisons only

The common far thresholds of a controlled family are thresholds in the rate and gap inequalities. A family
may list further comparisons, and the bounds of a primitive may use them. The differentiated Taylor
comparison bounds the ordinary derivatives on all rooms, so the same tests form a controlled family which
lists only its rate and gap comparisons. Bounds along this family are bounds along the original one.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–77,110–127`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.RateFamily

open Filter Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.InversePackets.DatumEstimates
open Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-- The ordinary derivatives of a controlled family are bounded on all its rooms.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–62,110–127`. -/
theorem exists_derivative_bound (A : ControlledPacketTests F b R ι) :
    ∃ D : ℝ, ∀ i sign (band : Fin m) z, z ∈ ((A.test i).geometry.room sign band).domain →
      ‖deriv (A.test i).ordinary.value z‖ ≤ D := by
  obtain ⟨K, nonneg, taylor⟩ := A.ordinary_derivative_taylor
  have height := controlledFamily_height_square A A.commonBound le_rfl
  refine ⟨K * max 0 (A.commonBound ^ 2) + K, fun i sign band z inside => ?_⟩
  let O := (A.test i).ordinary
  have domain : z ∈ O.domain := ((A.test i).room_ordinary_range inside).1
  have point : (z.re : ℂ) + Complex.I * z.im = z := by rw [mul_comm Complex.I, Complex.re_add_im]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  let f := fun w => O.value w j
  let ref := fun w => (O.real_reference w j : ℂ)
  have differential : HasDerivAt O.value (deriv O.value z) z :=
    (O.holomorphic z domain).differentiableAt.hasDerivAt
  have component : deriv f z = deriv O.value z j :=
    ((ContinuousLinearMap.proj j : ComplexSpace n →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z differential).deriv
  have analytic : AnalyticOnNhd ℂ f O.domain := fun w hw => (analyticAt_pi_iff.mp (O.holomorphic w hw)) j
  have vertical : realJet 1 (fun y => f ((z.re : ℂ) + Complex.I * y)) z.im = Complex.I * deriv f z := by
    have line : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := by rw [← mul_comm Complex.I, point]
    simpa only [← mul_comm Complex.I, pow_one, iteratedDeriv_one, point] using
      holomorphicLine_realJet O.domain_open analytic z.im Complex.I (z.re : ℂ) 1 (by rwa [line])
  have linear : realJet 1 (realTaylor 1 ref z.re) z.im = Complex.I * realJet 1 ref z.re := by
    norm_num [Hilbert16.FlagPaths.realJet_realTaylor, Finset.sum_range_succ]
  obtain ⟨jets, control⟩ := taylor i sign band j z.re z.im (point.symm ▸ inside)
  have slope := jets 1 le_rfl (le_max_left _ _)
  have error := control 1 1 (le_max_left _ _) le_rfl le_rfl
  change ‖realJet 1 (fun y => f ((z.re : ℂ) + Complex.I * y)) z.im -
    realJet 1 (realTaylor 1 ref z.re) z.im‖ ≤ K * |z.im| ^ (1 + 1 - 1) at error
  rw [vertical, linear, ← mul_sub, norm_mul, Complex.norm_I, one_mul,
    show 1 + 1 - 1 = (1 : ℕ) from rfl, pow_one] at error
  rw [← component]
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add error slope)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((height i sign band z inside).trans (le_max_right _ _)) nonneg) le_rfl)

/-- The same tests with their rate and gap comparisons only. Source: `04-calculus.tex:46–77`. -/
def rateFamily (A : ControlledPacketTests F b R ι) : ControlledPacketTests F b R ι :=
  { A with
    threshold := rateGapThreshold A
    logarithm_comparisons := fun j => rateGapThreshold_complete A (.inl ⟨j, rfl⟩)
    speed_comparisons := fun j => rateGapThreshold_complete A (.inr (.inl ⟨j, rfl⟩))
    gap_comparisons := fun i j h => rateGapThreshold_complete A (.inr (.inr (.inl ⟨i, j, h, rfl⟩)))
    speed_gap_comparisons := fun i j h => rateGapThreshold_complete A (.inr (.inr (.inr ⟨i, j, h, rfl⟩)))
    comparisons_diverge := fun i e he => A.comparisons_diverge i e (rateGapThreshold_shape A he).2
    ordinary_room_growth := OrdinaryRoomGrowth.of_deriv_bound A.test _ A.bufferBound A.buffer_bound
      (exists_derivative_bound A).choose fun i sign j z hz _ _ => (exists_derivative_bound A).choose_spec i sign j z hz }

variable {A : ControlledPacketTests F b R ι}

/-- Every comparison of a threshold taken from the rate family is a rate or a gap. -/
theorem rates {H : RateThreshold m} (listed : ∀ e ∈ H.comparisons, ∃ t ∈ (rateFamily A).threshold.comparisons, e.1 = t.1) :
    CommonFar A H := by
  intro e he
  obtain ⟨t, ht, same⟩ := listed e he
  rw [same]
  exact (rateGapThreshold_shape A ht).1

/-- Comparisons taken from the rate family are comparisons of the original family. -/
theorem listed {H : RateThreshold m} (h : ∀ e ∈ H.comparisons, ∃ t ∈ (rateFamily A).threshold.comparisons, e.1 = t.1) :
    ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1 := by
  intro e he
  obtain ⟨t, ht, same⟩ := h e he
  exact ⟨t, (rateGapThreshold_shape A ht).2, same⟩

/-- The rooms, the angles and the side weights are those of the original family. -/
theorem inAngularRooms (h : A.InAngularRooms) : (rateFamily A).InAngularRooms := h

variable {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Growth along the rate family is growth along the original family. -/
theorem growth {L : PacketRequest m n k b} {K : ℝ} (h : PacketLabelGrowth (rateFamily A) E L K) :
    PacketLabelGrowth A E L K := by
  obtain ⟨H, comparisons, at_threshold⟩ := h
  exact ⟨H, listed comparisons, ⟨at_threshold.raw_growth, at_threshold.side_growth,
    at_threshold.background_raw_growth, at_threshold.background_raw_side⟩⟩

private def uniform (B : UniformPacketBounds (rateFamily A) E) : UniformPacketBounds A E where
  constant := B.constant
  constant_positive := B.constant_positive
  threshold := B.threshold
  threshold_expressions := listed B.threshold_expressions
  coverage := B.coverage
  comparisons_diverge := B.comparisons_diverge
  raw_growth := B.raw_growth
  side_growth := B.side_growth
  background_raw_growth := B.background_raw_growth
  background_raw_side := B.background_raw_side
  background_jets := B.background_jets
  safe_columns := B.safe_columns
  transition := fun t ht => ⟨(B.transition t ht).truncation, (B.transition t ht).truncation_terms,
    (B.transition t ht).evaluation, (B.transition t ht).estimate⟩
  joinPrecision := B.joinPrecision
  joinPrecision_positive := B.joinPrecision_positive
  fringePrecision := B.fringePrecision
  fringePrecision_positive := B.fringePrecision_positive
  background_join := B.background_join
  background_fringe := B.background_fringe
  sourceCount := B.sourceCount
  sourcePrecision := B.sourcePrecision
  sourcePrecision_positive := B.sourcePrecision_positive
  sources := B.sources
  source_count := B.source_count
  source_precision := B.source_precision
  source_prefactor := B.source_prefactor
  source_cost_lower := B.source_cost_lower

private def index {B : UniformPacketBounds (rateFamily A) E} (s : PacketSourceIndex (uniform B)) :
    PacketSourceIndex B :=
  ⟨s.member, s.sign, s.band, s.atom, s.requested, s.word, s.word_requested, s.direction, s.index⟩

private def lossData {B : UniformPacketBounds (rateFamily A) E} (D : FixedSourceLossData (rateFamily A) E B) :
    FixedSourceLossData A E (uniform B) where
  normalization := D.normalization
  joinWeight := D.joinWeight
  joinWeight_nonnegative := D.joinWeight_nonnegative
  joinReserve := D.joinReserve
  joinReserve_positive := D.joinReserve_positive
  joinReserve_lt_one := D.joinReserve_lt_one
  join_precision_room := fun s => D.join_precision_room (index s)

private theorem lossBounds {B : UniformPacketBounds (rateFamily A) E} {D : FixedSourceLossData (rateFamily A) E B}
    {ε K : ℝ} {H : RateThreshold m} (loss : NumericalSourceLossBounds (rateFamily A) E B D ε K H) :
    NumericalSourceLossBounds A E (uniform B) (lossData D) ε K H where
  cost_large s := loss.cost_large (index s)
  cutoff_raw_loss s := loss.cutoff_raw_loss (index s)
  cutoff_background_raw_loss s := loss.cutoff_background_raw_loss (index s)
  cutoff_background_loss s := loss.cutoff_background_loss (index s)
  cutoff_rule_loss s := loss.cutoff_rule_loss (index s)
  cutoff_normalization_loss s := loss.cutoff_normalization_loss (index s)
  cutoff_scale_loss s := loss.cutoff_scale_loss (index s)
  join_normalization_loss s := loss.join_normalization_loss (index s)
  later_join_normalization_loss s := loss.later_join_normalization_loss (index s)
  join_factor_loss s := loss.join_factor_loss (index s)

/-- Bounds along the rate family are bounds along the original family. -/
def bounds (B : DifferentiatedPacketBounds (rateFamily A) E) : DifferentiatedPacketBounds A E where
  toUniformPacketBounds := uniform B.toUniformPacketBounds
  fixedSourceLossData := lossData B.fixedSourceLossData
  sourceLossEvent := by
    intro ε positive
    obtain ⟨K₀, G, comparisons, tail⟩ := B.sourceLossEvent ε positive
    exact ⟨K₀, G, listed comparisons, fun K H hK hH =>
      ⟨(tail K H hK hH).1, fun h => lossBounds ((tail K H hK hH).2 h)⟩⟩
  background_transition := fun l sign j t ht matchAt =>
    let T := B.background_transition l sign j t ht matchAt
    ⟨T.truncation, T.cutoff_positive, T.truncation_terms, T.evaluation, T.estimate, T.zero_child⟩
  background_label_transition := fun l sign j α t ht nonzero use =>
    let T := B.background_label_transition l sign j α t ht nonzero use
    ⟨T.truncation, T.truncation_terms, T.evaluation, T.estimate⟩
  differentiated_background_join := B.differentiated_background_join

/-- The losses of these bounds are paid by rate and gap thresholds. Source: `04-calculus.tex:59–72,115–122`. -/
theorem losses (B : DifferentiatedPacketBounds (rateFamily A) E) : NumericalSourceLossesOn (A := A) E (bounds B) := by
  intro ε positive
  obtain ⟨K₀, G, comparisons, tail⟩ := B.sourceLossEvent ε positive
  obtain ⟨nonneg, paid⟩ := tail K₀ ⟨B.threshold.comparisons ++ G.comparisons⟩ le_rfl
    fun _ h => List.mem_append_right _ h
  exact ⟨K₀, G, nonneg, rates comparisons, lossBounds (paid fun _ h => List.mem_append_left _ h)⟩

#print axioms exists_derivative_bound
#print axioms rateFamily
#print axioms bounds
#print axioms losses

end Hilbert16.CleanRoom.RateFamily
