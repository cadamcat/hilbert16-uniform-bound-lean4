import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.FringeRooms
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.P1Defs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Holomorphy of the finite-anchor kernels of a primary inner clock on their rooms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- For a primary inner clock, the room of the finite-anchor kernel in the bin `p` is open and the kernel is
holomorphic on it.

Proof sketch: openness as for `additivePrefix_boundedFringeKernel_room` (`O1Kernel.lean`), with the parameter
slot `y.2.1` (continuous) in place of `chartClock0Ord G y.2.2` and the open inner room
(`isOpen_additiveInnerRoom_local`). Holomorphy: `additivePrefix_largeFringeKernel` (`P1Defs.lean`) is
`largePrefactorUnit · Σ_{jQ} X.fringe … (binAnchor p) y.2.1 ζ w · invClockQ^jQ`; `analyticAt_largePrefactorUnit`,
`analyticAt_invClockQ` on the wide room, each fringe coefficient by `X.fringe_analytic` at `(y.2.1, ζ, w)` (all four
conditions from the room and the wide room), composed with the analytic map `y ↦ (y.2.1, ζ(y.1, y.2.2), chartBoundedOrd G y.2.2)`
(as in `Pending/PrefixBallFringe.lean` or the private `analyticOn_additiveInfiniteInner` of
`Pending/PrefixBallInfinite.lean:228`). Source: `06-additive.tex:1077–1078,1209–1300`. -/
theorem additivePrefix_largeFringeKernel_room (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (r₀ : Fin G.primaryCount)
    (uExp vExp : ℕ) (p : ℤ) :
    IsOpen (additiveFringeRoomPrim hmodel X G sign p) ∧
      AnalyticOnNhd ℂ (additivePrefix_largeFringeKernel hmodel X G word sign n' π r₀ uExp vExp p)
        (additiveFringeRoomPrim hmodel X G sign p) := by
  have hW : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G} :=
    (isOpen_additiveGeomRoom_aux hmodel X G (1 / 8) X.radius (by norm_num)).preimage
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hI : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) |
      y.2.1 ∈ additiveInnerRoom X.threshold X.angle sign} :=
    (isOpen_additiveInnerRoom_local X.threshold X.angle sign).preimage
      (continuous_fst.comp continuous_snd)
  have hN : IsOpen {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) | ‖y.2.1‖ < binAnchor p} :=
    isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const
  refine ⟨?_, ?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro y hy
    obtain ⟨hw, hin, hlt, hr⟩ := hy
    have hsa : ContinuousAt (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        additiveSmallArgs hmodel X G (z.1, z.2.2)) y :=
      (analyticAt_comp_of (analyticAt_proj1_22_local y)
        (analyticAt_additiveSmallArgs hmodel X G hw.1
          (lt_trans hw.2.1 (by norm_num)) (lt_trans hw.2.2.1 (by norm_num)))).continuousAt
    have hratio : ContinuousAt (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        ‖additiveSmallArgs hmodel X G (z.1, z.2.2) 0‖ ^ X.denominator * binAnchor p) y :=
      ((((continuous_apply (0 : Fin 5)).continuousAt.comp hsa).norm).pow _).mul continuousAt_const
    have hden : ContinuousAt (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        64 * ‖z.2.1‖) y :=
      (continuous_const.mul (continuous_norm.comp (continuous_fst.comp continuous_snd))).continuousAt
    have hev := hratio.eventually_lt hden hr
    filter_upwards [hW.mem_nhds hw, hI.mem_nhds hin, hN.mem_nhds hlt, hev] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4⟩
  · intro y hy
    obtain ⟨hw, hin, hlt, hr⟩ := hy
    have htarget := additiveGeomOrdDomain_subset_target X G hw.1
    have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
    have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
      (analyticAt_additiveSmallArgs hmodel X G hw.1
        (lt_trans hw.2.1 (by norm_num)) (lt_trans hw.2.2.1 (by norm_num)))
    have hbnd : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
      analyticAt_comp_of (analyticAt_proj22_local y)
        (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
    have hq_snd : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
      analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_fst (p := y.2))
    unfold additivePrefix_largeFringeKernel
    refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hw).mul
      (Finset.analyticAt_fun_sum _ fun jQ _ => ?_)
    have hf_at := X.fringe_analytic word sign n' π jQ (binAnchor p)
      (y.2.1, additiveSmallArgs hmodel X G (y.1, y.2.2), chartBoundedOrd G y.2.2)
      ⟨hin, hlt, hw.2.2.2, hroom_y, hr⟩
    exact (analyticAt_comp_of (hq_snd.prod (hargs.prod hbnd)) hf_at).mul
      ((analyticAt_invClockQ hmodel X G hw).pow jQ)

end Hilbert16.AdditiveA
