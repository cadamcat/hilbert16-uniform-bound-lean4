import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.Separation.JoinEnvelope
/-! # Join source costs at bounded clock values

The logarithm comparisons in the join estimates can be raised independently
of the anchor clock. The resulting source envelope bounds every join source
with the same clock allowance as that of the initial coupled threshold.
Source: `03-separation.tex:379–411,765–794,1357–1374`; `04-calculus.tex:59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}

/-- A common positive cost factor retains the half-exponential of every
actual join reference logarithm on one permitted threshold. -/
theorem exists_joinCost_reference_threshold_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {v c : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) (hc : 0 < c) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp ((A.test i).path.referenceLog j u / 2) ≤ c * (A.test i).path.joinCost j u := by
  obtain ⟨T, hT1, hT⟩ := exists_exp_half_le_scaled_exp_div_of_polylog
    A.commonBound c Q.polylogPower A.commonBound_positive hc
  let far := enlargeCoupledFarThresholdClockFree Q.far T
  refine ⟨far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i j u hready hstart
  obtain ⟨e, he, hexpr⟩ := A.logarithm_comparisons j
  have hfT := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
  rw [hexpr] at hfT
  change T ≤ (A.test i).path.referenceLog j u at hfT
  have hroom := far.room_ready i u hstart hready true j
  have hrate := ((A.test i).geometry.real_rate_bounds true j j u hroom).2
  have hfpos : 0 < (A.test i).path.referenceLog j u := zero_lt_one.trans_le (hT1.trans hfT)
  have hlog := Real.log_nonneg (hT1.trans hfT)
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + Real.log ((A.test i).path.referenceLog j u) by linarith)
    (Q.polylog_bound i)
  have hrate' : (A.test i).path.rate j u ≤ A.commonBound * (A.test i).path.referenceLog j u *
      (1 + Real.log ((A.test i).path.referenceLog j u)) ^ Q.polylogPower := by
    calc
      _ ≤ (A.test i).geometry.constant * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower := hrate
      _ ≤ A.commonBound * (A.test i).path.referenceLog j u *
          (1 + Real.log ((A.test i).path.referenceLog j u)) ^ (A.test i).geometry.polylogPower :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (A.geometry_bound i) hfpos.le) (pow_nonneg (by linarith) _)
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (mul_nonneg A.commonBound_positive.le hfpos.le)
  exact hT _ _ hfT ((A.test i).geometry.rates_positive true j u hroom) hrate'

/-- The actual join costs, including the common positive source-cost
prefactor, have one double-exponential lower bound on a common threshold. -/
theorem exists_joinCost_double_exponential_threshold_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i (j : Fin m) u, far.threshold.Ready (A.test i).path u →
        (A.test i).geometry.commonStart < u →
        Real.exp ((1 / 2 : ℝ) * Real.exp u) ≤ G.sourcePrecision * (A.test i).path.joinCost j u := by
  obtain ⟨base, baseClock, hbase, hcost⟩ :=
    exists_joinCost_reference_threshold_clockWithin G Q clock G.sourcePrecision_positive
  let far := enlargeCoupledFarThresholdClockFree base 0
  refine ⟨far, baseClock.enlargeClockFree _, fun i u h => hbase i u (raiseComparisonThreshold_ready_base h), ?_⟩
  intro i j u hready hstart
  let P := (A.test i).path
  have smallest := P.smallest_log u ((A.test i).geometry.path_start.trans_lt hstart)
  have last : j ≤ P.smallestNode := by
    have := P.smallest_last
    have := j.isLt
    change j.val ≤ P.smallestNode.val
    omega
  have reference : Real.exp u ≤ P.referenceLog j u := by
    rcases lt_or_eq_of_le last with before | same
    · obtain ⟨e, he, hexpr⟩ := A.gap_comparisons j P.smallestNode before
      have gap := enlargeClockFree_level hready he (by rw [hexpr]; trivial)
      rw [hexpr] at gap
      simp only [RateExpression.eval] at gap
      dsimp only [P] at smallest ⊢
      linarith
    · rw [same, smallest]
  calc
    _ ≤ Real.exp ((A.test i).path.referenceLog j u / 2) := Real.exp_le_exp.mpr (by linarith)
    _ ≤ G.sourcePrecision * (A.test i).path.joinCost j u :=
      hcost i j u (raiseComparisonThreshold_ready_base hready) hstart

/-- Every active actual join source inherits the same double-exponential
cost lower bound, using its supported original band and cost comparison. -/
theorem exists_joinSource_double_exponential_threshold_clockWithin (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      ∀ i sign (q : Fin (G.packet i sign).sourceCount) (j : Fin m)
        (hj : j < (G.packet i sign).sourceBand q),
        ((G.packet i sign).source q).mechanism = .join j hj →
        ∀ z, far.threshold.Ready (A.test i).path z.re → ((G.packet i sign).source q).value z ≠ 0 →
          Real.exp ((1 / 2 : ℝ) * Real.exp z.re) ≤ ((G.packet i sign).source q).cost z := by
  obtain ⟨far, farClock, _, hcost⟩ := exists_joinCost_double_exponential_threshold_clockWithin G Q clock
  refine ⟨far, farClock, ?_⟩
  intro i sign q j hj hmechanism z hready hnonzero
  have hband := (G.packet i sign).source_in_band q hnonzero
  have hstart := (A.test i).geometry.commonStart_lt_of_mem_room hband
  have hcomp := ((G.packet i sign).source q).cost_comparison z hband
    (far.packet_ready i z.re hready) hnonzero
  rw [hmechanism] at hcomp
  change ((G.packet i sign).source q).costLower * (A.test i).path.joinCost j z.re ≤
    ((G.packet i sign).source q).cost z at hcomp
  have hpositive : 0 ≤ (A.test i).path.joinCost j z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign j z.re (far.room_ready i z.re hstart hready sign j)).le
  exact (hcost i j z.re hready hstart).trans
    ((mul_le_mul_of_nonneg_right (G.source_cost i sign q) hpositive).trans hcomp)

#print axioms exists_joinSource_double_exponential_threshold_clockWithin

end Hilbert16.CleanRoom
