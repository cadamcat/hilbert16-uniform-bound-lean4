import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
/-! # Numerical floors without increasing the anchor-clock allowance

Absolute floors for a coupled domain are enforced through logarithm comparisons.
The smallest reference logarithm is `exp u`, so a sufficiently high threshold on
that comparison puts the point beyond any absolute floor. The anchor-clock
comparisons of the original threshold are retained at their original values.
Source: `02-flags.tex:288–295`; `03-separation.tex:91–112,1335–1394`; `04-calculus.tex:59–72`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)} {p : Fin m} {ell : Space m}
  {G : CoupledFamily A E p ell}

/-- Enlarge a coupled threshold by raising the clock-free comparisons of the family. -/
def enlargeCoupledFarThresholdClockFree (base : CoupledFarThreshold G) (level : ℝ) :
    CoupledFarThreshold G := by
  classical
  refine {
    threshold := raiseComparisonThreshold base.threshold
      ⟨A.threshold.comparisons.filter (fun e => decide e.1.ClockFree)⟩ level
    expressions := ?_
    packet_ready := fun i u ready => base.packet_ready i u (raiseComparisonThreshold_ready_base ready) }
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact base.expressions e he
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    exact ⟨t, (List.mem_filter.mp ht).1, rfl⟩

/-- Raising the clock-free comparisons keeps any bound on the anchor-clock comparisons. -/
theorem ClockValuesAtMost.enlargeClockFree {base : CoupledFarThreshold G} {v : ℝ}
    (h : ClockValuesAtMost base.threshold v) (level : ℝ) :
    ClockValuesAtMost (enlargeCoupledFarThresholdClockFree base level).threshold v := by
  classical
  intro e he clock
  rcases List.mem_append.mp he with he | he
  · exact h e he clock
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp he
    have free : t.1.ClockFree := of_decide_eq_true (List.mem_filter.mp ht).2
    change t.1 = RateExpression.sinceAnchor at clock
    rw [clock] at free
    exact (show False from free).elim

/-- A comparison independent of the anchor clock reaches the raised level. -/
theorem enlargeClockFree_level {base : CoupledFarThreshold G} {level u : ℝ} {i : ι}
    (ready : (enlargeCoupledFarThresholdClockFree base level).threshold.Ready (A.test i).path u)
    {e : RateExpression m × ℝ} (mem : e ∈ A.threshold.comparisons) (free : e.1.ClockFree) :
    level ≤ e.1.eval (A.test i).path u := by
  classical
  exact raiseComparisonThreshold_level ready (List.mem_filter.mpr ⟨mem, decide_eq_true free⟩)

/-- An absolute real floor can be added while preserving readiness of the old comparisons and the
bound on anchor-clock values. -/
theorem exists_coupled_threshold_real_floor_clockWithin (base : CoupledFarThreshold G) {v : ℝ}
    (bounded : ClockValuesAtMost base.threshold v) (U : ℝ) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).path.start ≤ u → far.threshold.Ready (A.test i).path u → U < u := by
  classical
  let far := enlargeCoupledFarThresholdClockFree base (Real.exp (U + 1))
  refine ⟨far, bounded.enlargeClockFree _, fun _ _ h => raiseComparisonThreshold_ready_base h, ?_⟩
  intro i u start ready
  obtain ⟨e, he, same⟩ := A.logarithm_comparisons (A.test i).path.smallestNode
  have free : e.1.ClockFree := by rw [same]; trivial
  have eligible : e ∈ A.threshold.comparisons.filter (fun e => decide e.1.ClockFree) :=
    List.mem_filter.mpr ⟨he, decide_eq_true free⟩
  have h := raiseComparisonThreshold_level ready eligible
  rw [same] at h
  change Real.exp (U + 1) ≤ (A.test i).path.referenceLog (A.test i).path.smallestNode u at h
  rw [smallest_log_of_start_le _ start] at h
  linarith [Real.exp_le_exp.mp h]

#print axioms enlargeCoupledFarThresholdClockFree
#print axioms ClockValuesAtMost.enlargeClockFree
#print axioms exists_coupled_threshold_real_floor_clockWithin

end Hilbert16.CleanRoom
