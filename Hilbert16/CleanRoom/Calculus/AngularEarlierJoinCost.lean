import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourceRatios.Part1
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRectangleClockCases
import Hilbert16.CleanRoom.Calculus.ClockFreeFarThreshold
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.NumberTubeGeometry
import Hilbert16.CleanRoom.Calculus.TerminalTubeGeometryClock
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.PrecedingTubeAdmissible
import Hilbert16.Separation.SourceEscape
/-! # The cost of earlier gluing sources

A gluing source strictly below the preceding level has a growing
logarithmic gap from that level. On a common forward threshold its cost
pays any fixed multiple of the preceding join cost.
Source: `03-separation.tex:521–541,776–795,959–998`.
-/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

set_option maxHeartbeats 1500000 in
/-- A strict gap allows a prescribed factor in the comparison of join costs. -/
theorem exists_earlier_joinCost_arbitrary_clockWithin (Q : CoupledQuantitativeControl G)
    (base : CoupledFarThreshold G) {v N : ℝ} (clock : ClockValuesAtMost base.threshold v) (N0 : 0 < N) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (j r : Fin m) (u : ℝ), (A.test i).geometry.commonStart < u →
        far.threshold.Ready (A.test i).path u → j < r →
        N * (A.test i).path.joinCost r u ≤ (A.test i).path.joinCost j u := by
  let B := A.commonBound
  have B0 : 0 < B := A.commonBound_positive
  obtain ⟨level, level1, exponential⟩ :=
    exists_rate_polylog_le_exp (N * (1 + B)) Q.polylogPower (mul_pos N0 (by linarith))
  let far := enlargeCoupledFarThresholdClockFree base level
  refine ⟨far, clock.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i j r u start ready earlier
  let P := (A.test i).path
  let g := P.referenceLog j u - P.referenceLog r u
  let w := g * (1 + Real.log g) ^ Q.polylogPower
  have hj : ((A.test i).geometry.room true j).start < u := by rwa [(A.test i).geometry.common_start]
  have hr : ((A.test i).geometry.room true r).start < u := by rwa [(A.test i).geometry.common_start]
  have jrPos : 0 < P.rate j u := (A.test i).geometry.rates_positive true j u hj
  have rrPos : 0 < P.rate r u := (A.test i).geometry.rates_positive true r u hr
  have rrOne : 1 ≤ P.rate r u := by
    obtain ⟨e, mem, named⟩ := A.speed_comparisons r
    have h := enlargeClockFree_level ready mem (by rw [named]; trivial)
    rw [named] at h
    exact level1.trans h
  have hg : level ≤ g := by
    obtain ⟨e, mem, named⟩ := A.gap_comparisons j r earlier
    have h := enlargeClockFree_level ready mem (by rw [named]; trivial)
    rw [named] at h
    dsimp only [RateExpression.eval] at h
    dsimp only [g, P]
    linarith only [h]
  have g1 := level1.trans hg
  have log0 := Real.log_nonneg g1
  have base1 : 1 ≤ 1 + Real.log g := by linarith only [log0]
  have w1 : 1 ≤ w := one_le_mul_of_one_le_of_one_le g1 (one_le_pow₀ base1)
  have gr : P.rate j u - P.rate r u ≤ B * w := by
    calc
      _ ≤ (A.test i).geometry.constant * g *
          (1 + Real.log g) ^ (A.test i).geometry.polylogPower :=
        ((A.test i).geometry.real_gap_bounds true j j r u hj earlier).2
      _ ≤ B * g * (1 + Real.log g) ^ Q.polylogPower :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right (A.geometry_bound i) (zero_le_one.trans g1))
          (pow_le_pow_right₀ base1 (Q.polylog_bound i))
          (pow_nonneg (zero_le_one.trans base1) _)
          (mul_nonneg B0.le (zero_le_one.trans g1))
      _ = B * w := by dsimp only [w]; ring
  have rrBound : P.rate j u ≤ P.rate r u * ((1 + B) * w) := by
    have first := mul_le_mul_of_nonneg_left w1 rrPos.le
    have second := mul_le_mul_of_nonneg_right rrOne (mul_nonneg B0.le (zero_le_one.trans w1))
    nlinarith only [gr, first, second]
  have speed : N * P.rate j u ≤ P.rate r u * Real.exp g := by
    calc
      _ ≤ N * (P.rate r u * ((1 + B) * w)) := mul_le_mul_of_nonneg_left rrBound N0.le
      _ = P.rate r u * ((N * (1 + B)) * g * (1 + Real.log g) ^ Q.polylogPower) := by
        dsimp only [w]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exponential g hg) rrPos.le
  have scales : P.scale j u = P.scale r u * Real.exp g := by
    dsimp only [FreePath.scale, g]
    rw [← Real.exp_add]
    congr 1
    ring
  change N * (P.scale r u / P.rate r u) ≤ P.scale j u / P.rate j u
  rw [← mul_div_assoc, div_le_div_iff₀ rrPos jrPos, scales]
  calc
    _ = P.scale r u * (N * P.rate j u) := by ring
    _ ≤ P.scale r u * (P.rate r u * Real.exp g) := mul_le_mul_of_nonneg_left speed (Real.exp_pos _).le
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
/-- On a preceding rectangle only the immediately preceding seam may
need its own fixed precision. Older seams have a spare rate factor. -/
theorem exists_joinSource_preceding_proxy_withOlderFactor_clockWithin
    (Q : CoupledQuantitativeControl G) (B : CoupledProxyFamily G) (base : CoupledFarThreshold G)
    {v N : ℝ} (clock : ClockValuesAtMost base.threshold v)
    (proxyClock : ClockValuesAtMost B.far.threshold v) (N0 : 0 < N)
    {W ε : ℝ} (hW : 0 < W) (hε : 0 < ε) (hεW : ε < W) :
    ∃ (far : CoupledFarThreshold G) (M : ℝ), ClockValuesAtMost far.threshold v ∧
      M = admissibleTubeSlope m W ε ∧ 0 < M ∧ 64 * W ≤ M ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ (i : ι) (sign : Bool) (hp : 0 < p.val) (q : Fin (G.packet i sign).sourceCount)
        (j : Fin m) (hj : j < (G.packet i sign).sourceBand q) (z : ℂ),
        PrecedingTubeAdmissible A p i hp →
        (B.narrowing i).geometry.commonStart < z.re → far.threshold.Ready (A.test i).path z.re →
        (A.test i).geometry.commonStart + Real.exp (-z.re) / 32 < z.re →
        M ≤ precedingSlope (A.test i).path p hp z.re →
        |z.im| ≤ 2 * W / (A.test i).path.rate (previousLevel p hp) z.re →
        ((G.packet i sign).source q).value z ≠ 0 →
        (if j < previousLevel p hp then N else 1) *
          (Real.exp (-ε) * (Real.exp (B.logarithm i (previousLevel p hp) z).re /
            (A.test i).path.rate (previousLevel p hp) z.re)) ≤
          (SourceMechanism.join j hj : SourceMechanism C ((G.packet i sign).sourceBand q)).baseline
            sign (A.test i) z := by
  obtain ⟨floor, floorClock, hbase, gains⟩ :=
    exists_earlier_joinCost_arbitrary_clockWithin Q base clock N0
  obtain ⟨far, M, farClock, M_eq, M_pos, M_large, floorReady, geometry⟩ :=
    exists_preceding_tube_geometry_of_admissible_displayed_clockWithin B Q floor floorClock proxyClock hW hε hεW
  refine ⟨far, M, farClock, M_eq, M_pos, M_large,
    fun i u ready => hbase i u (floorReady i u ready), ?_⟩
  intro i sign hp q j hj z tube start ready margin slope height active
  let r := previousLevel p hp
  have geom := geometry i hp z tube start ready margin slope height
  have rate := rate_pos_of_proxy_mem B r geom.1
  have re := (abs_le.mp geom.2.1).2
  have point := (G.packet i sign).source_in_band q active
  have after : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using point.1
  have earlier : j ≤ r := by
    have bound := (G.packet i sign).sourceBand_le q
    change j.val ≤ p.val - 1
    change j.val < ((G.packet i sign).sourceBand q).val at hj
    change ((G.packet i sign).sourceBand q).val ≤ p.val at bound
    omega
  have previous : Real.exp (-ε) * (Real.exp (B.logarithm i r z).re / (A.test i).path.rate r z.re) ≤
      (A.test i).path.joinCost r z.re := by
    rw [← mul_div_assoc, ← Real.exp_add]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [re])) rate.le
  change (if j < r then N else 1) *
    (Real.exp (-ε) * (Real.exp (B.logarithm i r z).re / (A.test i).path.rate r z.re)) ≤
      (A.test i).path.joinCost j z.re
  rcases earlier.lt_or_eq with before | same
  · rw [if_pos before]
    exact (mul_le_mul_of_nonneg_left previous N0.le).trans (gains i j r z.re after (floorReady i z.re ready) before)
  · subst j
    simpa only [lt_irrefl, if_false, one_mul] using previous

#print axioms exists_earlier_joinCost_arbitrary_clockWithin
#print axioms exists_joinSource_preceding_proxy_withOlderFactor_clockWithin

end Hilbert16.CleanRoom
