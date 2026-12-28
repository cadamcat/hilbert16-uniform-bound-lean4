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
import Hilbert16.CleanRoom.Calculus.TerminalCutoffClock
import Hilbert16.CleanRoom.Calculus.TerminalInnerComparisonClock
import Hilbert16.Separation.InnerProxyData
import Hilbert16.Separation.JoinEnvelope
import Hilbert16.Separation.LateralGluing
import Hilbert16.Separation.OuterBandComparison
import Hilbert16.Separation.OuterDerivativeThreshold
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.RootNarrowing
/-! # Numerical gates on the outer proxy band

The adjacent-band errors decay exponentially on the common cut. The
outer derivative comparison places its real floor with the smallest
reference logarithm. Both retain the clock allowance of the source.
Source: `03-separation.tex:91–112,321–433,1335–1427`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- The exponentially small outer-band comparison keeps the clock allowance. -/
theorem exists_fullCoupled_outer_band_comparison_threshold_clockWithin
    (G : CoupledFamily A E p ell) (Q : CoupledQuantitativeControl G)
    {v : ℝ} (clock : ClockValuesAtMost Q.far.threshold v) :
    ∃ (far : CoupledFarThreshold G) (K : ℝ), 0 < K ∧ ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → Q.far.threshold.Ready (A.test i).path u) ∧
      ∀ i sign (r : Fin m) z, p ≤ r →
        z ∈ ((A.test i).geometry.room sign p).domain →
        z ∈ coupledDomain (rootClippedGeometry (A.test i).geometry) sign p →
        far.threshold.Ready (A.test i).path z.re →
        ‖fullRawLog G i r z - ((A.test i).geometry.determination sign p).logarithm r z‖ ≤
            K * Real.exp (-z.re) ∧
          ‖fullCoupledRate G i r z - ((A.test i).geometry.determination sign p).scale r z‖ ≤
            K * Real.exp (-z.re) := by
  obtain ⟨comparison, D, hD, comparisonClock, hQ, hcomparison⟩ :=
    exists_adjacent_band_join_estimate_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p clock
  obtain ⟨far, farClock, hfar, hdamping⟩ :=
    exists_join_damping_threshold_at_clockWithin G (Hilbert16.Separation.CoupledQuantitativeControl.innerProxyInputs Q) p comparison hD.le clock comparisonClock
  refine ⟨far, 2 * G.bounds.constant, mul_pos (by norm_num) G.bounds.constant_positive, farClock,
    fun i u h => hQ i u (hfar i u h), ?_⟩
  intro i sign r z hpr hband hd hready
  apply fullCoupled_outer_band_comparison Q
    (mul_nonneg (mul_nonneg (by norm_num) G.bounds.constant_positive.le) (Real.exp_pos _).le)
    hpr hband hd
  intro j hj hindex hcollar
  have hnext : (⟨j.val + 1, by omega⟩ : Fin m) = p := Fin.ext hindex
  have hpath := (A.test i).geometry.commonStart_lt_of_mem_room hband
  have hJ : 0 ≤ (A.test i).path.joinCost j z.re :=
    div_nonneg (Real.exp_pos _).le
      ((A.test i).geometry.rates_positive sign j z.re
        (far.room_ready i z.re hpath hready sign j)).le
  have hloss : 0 ≤ Q.cutoffLoss.value z.re * (A.test i).path.joinCost j z.re :=
    mul_nonneg (Q.cutoffLoss.nonnegative _) hJ
  have hsmall : Real.exp (D * (A.test i).path.referenceLog p z.re -
      G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ≤ 2 * Real.exp (-z.re) :=
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right hloss)).trans
      (hdamping i j z.re hj.le hready hpath)
  have hbound : G.bounds.constant * Real.exp (D * (A.test i).path.referenceLog p z.re -
      G.bounds.joinPrecision * (A.test i).path.joinCost j z.re) ≤
      (2 * G.bounds.constant) * Real.exp (-z.re) :=
    (mul_le_mul_of_nonneg_left hsmall G.bounds.constant_positive.le).trans_eq (by ring)
  have hprNat : p.val ≤ r.val + 1 := by change p.val ≤ r.val at hpr; omega
  obtain ⟨hlog, hscale⟩ := hcomparison i sign j hj r z hcollar hprNat (hfar i z.re hready)
  rw [hnext] at hlog hscale
  exact ⟨hlog.trans hbound, (hscale hpr).trans hbound⟩

/-- The real floor for the outer derivative does not raise an anchor clock. -/
theorem exists_coupled_outer_derivative_threshold_clockWithin (base : CoupledFarThreshold G)
    (Q : CoupledQuantitativeControl G) (realFloor : ℝ)
    {v : ℝ} (clockBound : ClockValuesAtMost base.threshold v) :
    ∃ far : CoupledFarThreshold G, ClockValuesAtMost far.threshold v ∧
      (∀ i u, far.threshold.Ready (A.test i).path u → base.threshold.Ready (A.test i).path u) ∧
      ∀ i u, (A.test i).geometry.commonStart < u → far.threshold.Ready (A.test i).path u →
        realFloor ≤ u ∧ (A.test i).geometry.error.value u < 1 ∧
        18 ≤ (A.test i).path.referenceLog p u ∧
        2 * (A.test i).geometry.epsilon p ≤ (A.test i).path.rate p u := by
  obtain ⟨geometryFar, geometryClock, hbase, hgeometry⟩ :=
    exists_coupled_threshold_error_and_height_clockWithin base clockBound
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨clock, clockBound, hclockBase, hfloor⟩ :=
    exists_coupled_threshold_real_floor_clockWithin geometryFar geometryClock realFloor
  let level := max 18 (2 * Q.epsilon p)
  let far := enlargeCoupledFarThresholdClockFree clock level
  refine ⟨far, clockBound.enlargeClockFree _, fun i u h => hbase i u (hclockBase i u
    (raiseComparisonThreshold_ready_base h)), ?_⟩
  intro i u hpath hready
  have hclock := raiseComparisonThreshold_ready_base hready
  have herror := (hgeometry i u (hclockBase i u hclock) hpath).1
  obtain ⟨logComparison, hlogComparison, hlogExpression⟩ := A.logarithm_comparisons p
  have hlog := enlargeClockFree_level hready hlogComparison (by rw [hlogExpression]; trivial)
  rw [hlogExpression] at hlog
  change level ≤ (A.test i).path.referenceLog p u at hlog
  obtain ⟨speedComparison, hspeedComparison, hspeedExpression⟩ := A.speed_comparisons p
  have hspeed := enlargeClockFree_level hready hspeedComparison (by rw [hspeedExpression]; trivial)
  rw [hspeedExpression] at hspeed
  change level ≤ (A.test i).path.rate p u at hspeed
  refine ⟨(hfloor i u ((A.test i).geometry.path_start.trans_lt hpath).le hclock).le, lt_of_le_of_lt herror (by norm_num),
    (le_max_left _ _).trans hlog, ?_⟩
  rw [Q.epsilon_fixed i p]
  exact (le_max_right _ _).trans hspeed

#print axioms exists_fullCoupled_outer_band_comparison_threshold_clockWithin
#print axioms exists_coupled_outer_derivative_threshold_clockWithin

end Hilbert16.CleanRoom
