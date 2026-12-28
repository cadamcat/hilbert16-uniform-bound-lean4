import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.CutoffFringe
import Hilbert16.Separation.FinalDerivative
import Hilbert16.Separation.ForwardDomains
import Hilbert16.Separation.JoinEnvelope
/-!
One permitted numerical threshold supplies the logarithmic, speed,
angular-error and real-coordinate floors for the outer derivative estimate.
All choices precede individual members and working cuts.
Source: §3, lines 91–112 and 413–433.
-/

open Set Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Existing comparison expressions give all real floors needed for the
outer derivative bound while retaining the original readiness. -/
theorem exists_coupled_outer_derivative_threshold (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) (realFloor : ℝ) :
    ∃ far : CoupledFarThreshold G,
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        realFloor ≤ u ∧ (A.test i).geometry.error.value u < 1 ∧
        18 ≤ (A.test i).path.referenceLog p u ∧
        2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u := by
  obtain ⟨geometryFar, hbase, hgeometry⟩ := exists_coupled_threshold_error_and_height base
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨clock, hclockBase, hfloor⟩ := exists_coupled_threshold_real_floor geometryFar realFloor
  let level := max 18 (2 * Q.epsilon p)
  let far := enlargeCoupledFarThreshold clock level
  refine ⟨far, fun i u h => hbase i u (hclockBase i u
    (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i u hpath hready
  have hclock := raiseComparisonThreshold_ready_base hready
  have herror := (hgeometry i u (hclockBase i u hclock) hpath).1
  obtain ⟨logComparison, hlogComparison, hlogExpression⟩ := A.logarithm_comparisons p
  have hlog := raiseComparisonThreshold_level hready hlogComparison
  rw [hlogExpression] at hlog
  change level ≤ (A.test i).path.referenceLog p u at hlog
  obtain ⟨speedComparison, hspeedComparison, hspeedExpression⟩ := A.speed_comparisons p
  have hspeed := raiseComparisonThreshold_level hready hspeedComparison
  rw [hspeedExpression] at hspeed
  change level ≤ (A.test i).path.rate p u at hspeed
  refine ⟨(hfloor i u ((A.test i).geometry.path_start.trans_lt hpath).le hclock).le, lt_of_le_of_lt herror (by norm_num),
    (le_max_left _ _).trans hlog, ?_⟩
  rw [Q.epsilon_fixed i p]
  exact (le_max_right _ _).trans hspeed

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_coupled_outer_derivative_threshold
