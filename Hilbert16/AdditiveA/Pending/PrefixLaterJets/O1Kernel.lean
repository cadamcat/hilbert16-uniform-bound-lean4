import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.O1Defs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Holomorphy of the finite-anchor kernels of an ordinary inner clock on their rooms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- For an ordinary inner clock, the room of the finite-anchor kernel in the bin `p` is open and the kernel is
holomorphic on it.

Proof sketch: openness: the wide room is open (`isOpen_additiveGeomRoom_aux`), and on its preimage the maps
`y ↦ chartClock0Ord G y.2.2` and `y ↦ additiveSmallArgs hmodel X G (y.1, y.2.2) 0` are continuous
(`analyticAt_chartClock0Ord` via `additiveGeomOrdDomain_subset_target`; `analyticAt_additiveSmallArgs`), so the two
strict inequalities define an open subset (`ContinuousOn.isOpen_inter_preimage`, as in `isOpen_additivePrefixDomain`,
`PrefixShifts.lean`). Holomorphy: `additivePrefix_boundedFringeKernel` (`O1Defs.lean`) is
`boundedFringePrefactorUnit · Σ_{jQ} X.fringe … (binAnchor p) q_ord ζ w · invClockQ^jQ`; the unit and `invClockQ` are
analytic on the wide room (as in `Pending/PrefixBallOrdinary.lean` for the fringe branch: `chargePower`, `Complex.log` at
`q_ord ∈ slitPlane`, `ordinary_clock0_mem_innerRoom_on_geomOrd`, `PrefixShifts.lean:582`); each fringe coefficient by
`X.fringe_analytic` (`ChargeData.lean`) at `(q_ord, ζ, w)`: `q_ord ∈ additiveInnerRoom` (`ordinary_clock0_mem_innerRoom_on_geomOrd`),
`‖q_ord‖ < binAnchor p` and the ratio from the room, `ζ ∈ ball 0 X.radius` and `w ∈ X.room` from the wide room.
Source: `06-additive.tex:1077–1078,1209–1300`. -/
theorem additivePrefix_boundedFringeKernel_room (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {v : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (vExp : ℕ) (p : ℤ) :
    IsOpen (additiveFringeRoomOrd hmodel X G p) ∧
      AnalyticOnNhd ℂ (additivePrefix_boundedFringeKernel hmodel X G word sign n' π vExp p)
        (additiveFringeRoomOrd hmodel X G p) := by
  -- The clock and the small arguments are analytic on the wide room.
  have hclock : ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G →
      AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        chartClock0Ord G z.2.2) y := by
    intro y hy
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hc0_y : y.2.2 ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
    exact analyticAt_comp_of (analyticAt_proj22_local y) (analyticAt_chartClock0Ord G hc0_y)
  have hsmall : ∀ y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n),
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G →
      AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        additiveSmallArgs hmodel X G (z.1, z.2.2) 0) y := by
    intro y hy
    have hA := analyticAt_comp_of (analyticAt_proj1_22_local y)
      (analyticAt_additiveSmallArgs hmodel X G hy.1
        (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
    exact analyticAt_pi_iff.mp hA 0
  -- Openness: the room is the wide room cut by two strict inequalities of continuous functions.
  have hU : IsOpen ((fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => (y.1, y.2.2)) ⁻¹'
      additiveGeomWideRoom hmodel X G) :=
    (isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage (by fun_prop)
  have hcont1 : ContinuousOn (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
      ‖chartClock0Ord G y.2.2‖) ((fun y => (y.1, y.2.2)) ⁻¹' additiveGeomWideRoom hmodel X G) :=
    fun y hy => ((hclock y hy).continuousAt.norm).continuousWithinAt
  have hcont2 : ContinuousOn (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
      64 * ‖chartClock0Ord G y.2.2‖ -
        ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p)
      ((fun y => (y.1, y.2.2)) ⁻¹' additiveGeomWideRoom hmodel X G) :=
    fun y hy => ((continuousAt_const.mul (hclock y hy).continuousAt.norm).sub
      (((hsmall y hy).continuousAt.norm.pow X.denominator).mul continuousAt_const)).continuousWithinAt
  have hO1 : IsOpen (((fun y => (y.1, y.2.2)) ⁻¹' additiveGeomWideRoom hmodel X G) ∩
      (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => ‖chartClock0Ord G y.2.2‖) ⁻¹'
        Iio (binAnchor p)) :=
    hcont1.isOpen_inter_preimage hU isOpen_Iio
  have hO2 : IsOpen ((((fun y => (y.1, y.2.2)) ⁻¹' additiveGeomWideRoom hmodel X G) ∩
      (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => ‖chartClock0Ord G y.2.2‖) ⁻¹'
        Iio (binAnchor p)) ∩
      (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        64 * ‖chartClock0Ord G y.2.2‖ -
          ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p) ⁻¹'
        Ioi 0) :=
    (hcont2.mono Set.inter_subset_left).isOpen_inter_preimage hO1 isOpen_Ioi
  have hset : additiveFringeRoomOrd hmodel X G p =
      ((((fun y => (y.1, y.2.2)) ⁻¹' additiveGeomWideRoom hmodel X G) ∩
        (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => ‖chartClock0Ord G y.2.2‖) ⁻¹'
          Iio (binAnchor p)) ∩
        (fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
          64 * ‖chartClock0Ord G y.2.2‖ -
            ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p) ⁻¹'
          Ioi 0) := by
    ext y
    simp only [additiveFringeRoomOrd, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_Iio, Set.mem_Ioi, sub_pos, and_assoc]
  refine ⟨by rw [hset]; exact hO2, ?_⟩
  -- Holomorphy: the prefactor and the powers of `invClockQ` are analytic on the wide room, and each
  -- fringe coefficient is analytic at its point of the room by `X.fringe_analytic`.
  intro y hy
  obtain ⟨hyW, hyB, hyR⟩ := hy
  unfold additivePrefix_boundedFringeKernel
  have htarget := additiveGeomOrdDomain_subset_target X G hyW.1
  have hE_y : y.2.2 ∈ (additiveChartExtension G).domain := htarget.1.1.1.1.1
  have hc0_y : y.2.2 ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
  have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
  obtain ⟨hq_in, hq_slit⟩ := ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hyW.1
  have hqv : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartClock0Ord G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y) (analyticAt_chartClock0Ord G hc0_y)
  have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaQ hmodel X G hyW.1)
  have hlogQ : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        Complex.log (1 + additiveThetaQ hmodel G (z.1, z.2.2))) y :=
    (analyticAt_const.add haθQ).clog
      (slitPlane_one_add_of_norm_lt_half (lt_trans hyW.2.1 (by norm_num)))
  have hbg_i : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        (additiveChartExtension G).background z.2.2 (additiveOuterLeadNode hmodel G)) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      ((additiveChartExtension G).background_analytic _ _ hE_y)
  have hpref : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        boundedFringePrefactorUnit hmodel X G π vExp (z.1, z.2.2)) y :=
    ((((hqv.cpow analyticAt_const hq_slit).mul ((hqv.clog hq_slit).pow π.2.2.1)).mul
      ((analyticAt_const.mul hlogQ).cexp)).mul
      (((analyticAt_const.add hbg_i).add hlogQ).pow _))
  have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveSmallArgs hmodel X G hyW.1
      (lt_trans hyW.2.1 (by norm_num)) (lt_trans hyW.2.2.1 (by norm_num)))
  have hbnd : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
    analyticAt_comp_of (analyticAt_proj22_local y)
      (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
  refine hpref.mul (Finset.analyticAt_fun_sum _ fun jQ _ => ?_)
  have hf_at := X.fringe_analytic word sign n' π jQ (binAnchor p)
    (chartClock0Ord G y.2.2, additiveSmallArgs hmodel X G (y.1, y.2.2), chartBoundedOrd G y.2.2)
    ⟨hq_in, hyB, hyW.2.2.2, hroom_y, hyR⟩
  exact (analyticAt_comp_of (hqv.prod (hargs.prod hbnd)) hf_at).mul
    ((analyticAt_invClockQ hmodel X G hyW).pow jQ)

end Hilbert16.AdditiveA
