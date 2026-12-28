import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionScales
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayRatios
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleSmall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRead
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The conditioning powers on the selected first-order samples -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest Hilbert16.OneRateLayers

variable {i : Fin (D.d+1)} {ν : FlagExponent D.m} {q : ℕ}

namespace ScheduledThicknessOpening

variable {M : ℕ} (U : ScheduledThicknessOpening D i ((M+1) • ν) 0)

theorem sample_power (a : ℕ) :
    U.solved.result.field.monomial U.exponent (U.solved.result.anchors.point a) =
      D.field.monomial ν (D.anchors.point (U.selected a)) ^ (M+1) :=
  (U.sample_width a).trans (scheduled_monomial_power D ν _ _)

theorem sample_inverse (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (positive : 0 < ν)
    (z : Fin D.n) (last : z.val+1 = D.n) (B : ScheduledRatioGraph.Slice D z q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop,
      let L := U.ratioGraph.jacobian U.retest.paired z B (U.solved.result.anchors.point a)
      L.IsInvertible ∧ ‖L.inverse‖ ≤ C * (D.field.monomial ν (D.anchors.point (U.selected a)) ^ (M+1))⁻¹ := by
  obtain ⟨C, hC, bound⟩ :=
    U.inverse formation uncut (scheduled_positive_power (D := D) positive M) z last B
  refine ⟨C, hC, ?_⟩
  filter_upwards [(U.solved.result.near_self.tendsto_source strictMono_id).eventually bound] with a ha
  exact ⟨ha.1, ha.2.trans_eq (congrArg (fun w : ℝ => C * w⁻¹) (U.sample_power a))⟩

#print axioms sample_power
#print axioms sample_inverse

end ScheduledThicknessOpening

namespace ScheduledPromotionReplay.Calibrated.Solution

variable {l : ℕ} {O : OrdinaryFlag D.F l} {values : ℕ → ℝ}
  {R : ScheduledPromotionReplay D O values} {U : R.Calibrated} (G : U.Solution i)

def selected : ℕ → ℕ := R.clock ∘ R.selected ∘ G.chart.subsequence

theorem strict : StrictMono G.selected := R.strict.comp (R.grows.comp G.chart.strictMono)

theorem selected_hit (a : ℕ) :
    R.paired.project (G.chart.map (G.result.anchors.point a)) = D.anchors.point (G.selected a) := by
  rw [G.anchors, G.chart.exact_hit]
  exact R.samples.hit _

theorem sample_bound (transverse : ScheduledTransverse D i) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      |scheduledSamples D i (G.selected a)| ≤ K * G.result.field.monomial G.exponent (G.result.anchors.point a) := by
  obtain ⟨v, eq⟩ := G.signed_unit transverse
  let f (t : Space G.result.n) := lateralSign R.sign * Real.exp (-(R.constant + ∑ j, v j * t j))
  have cont : Continuous f := by unfold f; fun_prop
  have limit := ((cont.tendsto G.result.b).comp G.result.source_ordinary).abs
  have bound := limit.eventually (ge_mem_nhds (lt_add_one _))
  refine ⟨|f G.result.b| + 1, by positivity, ?_⟩
  filter_upwards [(G.result.near_self.tendsto_source strictMono_id).eventually bound] with a ha
  have read : scheduledSamples D i (G.selected a) =
      G.result.field.monomial G.exponent (G.result.anchors.point a) *
        f (packetOrdinaryInput (G.result.anchors.point a)) :=
    (G.samples a i).symm.trans (eq _ (G.result.anchors.admissible a))
  have pos : 0 < G.result.field.monomial G.exponent (G.result.anchors.point a) := Real.exp_pos _
  rw [read, abs_mul, abs_of_pos pos, mul_comm]
  exact mul_le_mul_of_nonneg_right ha pos.le

/-- All conditioning and the added divisor may be measured in
the original value of the transverse slot on the same clock.
Source: `05-elimination.tex:627–635,710–729`. -/
theorem sample_inverse (formation : ScheduledPreparedFormationOn source)
    (uncut : D.NoCut) (prior : ScheduledRebasedStart R.extension R.result)
    (transverse : ScheduledTransverse D i) (small : Tendsto (scheduledSamples D i) atTop (𝓝 0))
    (nz : ∀ᶠ a in atTop, scheduledSamples D i a ≠ 0)
    (z : Fin D.n) (last : z.val+1 = D.n) (B : ScheduledRatioGraph.Slice D z q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in atTop,
      let L := G.ratioGraph.jacobian R.paired z B (G.result.anchors.point a)
      let v := |scheduledSamples D i (G.selected a)|
      0 < v ∧ v ^ 2 ≤ G.result.field.monomial G.exponent (G.result.anchors.point a) ∧
        L.IsInvertible ∧ ‖L.inverse‖ ≤ C * (v ^ 2)⁻¹ := by
  obtain ⟨C, hC, bound⟩ := G.inverse formation uncut prior z last B
  obtain ⟨K, hK, cost⟩ := G.sample_bound transverse
  have close := small.abs
  rw [abs_zero] at close
  have near := close.eventually (ge_mem_nhds (inv_pos.mpr hK))
  refine ⟨C, hC, ?_⟩
  filter_upwards [(G.result.near_self.tendsto_source strictMono_id).eventually bound,
    G.strict.tendsto_atTop.eventually nz, G.strict.tendsto_atTop.eventually near, cost] with a h hn hle c
  have pos := abs_pos.mpr hn
  have pay : |scheduledSamples D i (G.selected a)| ^ 2 ≤
      G.result.field.monomial G.exponent (G.result.anchors.point a) := by
    rw [sq]
    exact (mul_le_mul hle c pos.le (inv_pos.mpr hK).le).trans_eq (inv_mul_cancel_left₀ hK.ne' _)
  exact ⟨pos, pay, h.1, h.2.trans (mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos pos _) pay) hC.le)⟩

#print axioms strict
#print axioms selected_hit
#print axioms sample_bound
#print axioms sample_inverse

end ScheduledPromotionReplay.Calibrated.Solution


end Hilbert16.CleanRoom.Route
