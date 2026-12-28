import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.DispersalEstimates
import Hilbert16.AdditiveA.Pending.PrefixBallFormal
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BinWindowProductGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedFringeUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.BoundedPrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.DoubleBinAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FiniteBinGrowth
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenDoubleFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.FrozenInnerFormalBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerClockMotion
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.InnerRoomMargin
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorOrdAnalytic
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.LargePrefactorUnitBound
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.PlanInputOrdinaryRoom
import Hilbert16.AdditiveA.Pending.PrefixColumnStructure.ShiftedOrdinaryAnalyticGrowth
import Hilbert16.AdditiveA.Pending.PrefixOuterFringeExtract
import Hilbert16.AdditiveA.Pending.PrefixWeightedScaleBase
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ErrorFromStart
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.PlanRoom
import Hilbert16.Retest.PrefixSupport
/-!
# Scale bounds of the bin-weighted prefix values

The second part (the first is `PrefixWeightedScaleBase.lean`; the outer fringe extraction is
`PrefixOuterFringeExtract.lean`). Source: `06-additive.tex:1209–1450`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A primary inner clock has a fixed analytic-room margin on every ready
positive band before its leading node. The threshold uses only the logarithm
and gap comparisons already present in the controlled family.
Source: `06-additive.tex:1209–1300,1436–1450`; `03-separation.tex:91–112`. -/
theorem additivePrefix_primaryInnerMargin (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (j : Fin m) (hj : 0 < j.val) (hjl : j.val ≤ (primaryLead (G.primary r₀)).val) :
    ∃ η : ℝ, 0 < η ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        Metric.closedBall (chartClock0Val G ((T.test i).input z)) η ⊆
          additiveInnerRoom X.threshold X.angle sign := by
  classical
  let pd := additivePrefixData_mk hmodel X G word
  let Pinit := buildInitialPlan_local
    ((additivePrefixJet hmodel X G word pd).toCore (additiveMap_nodes_pos hmodel G)) R
  let P₀ := G.primary r₀
  let l := primaryLead P₀
  have hcl : 0 < P₀.coefficient l := (Classical.choose_spec P₀.positive_leading).1
  have hlow : ∀ u, u < l → P₀.coefficient u = 0 :=
    (Classical.choose_spec P₀.positive_leading).2
  have hwplan : additivePrefixSideWeight hmodel X G word Pinit.working ≤
      (additivePrefixPlan hmodel X G word pd R).working.minimumSideWeight := le_max_right _ _
  have hwinner := (additivePrefixSideWeight_bounds hmodel X G word Pinit.working hwplan).2.2.2.2.2
  have hsw := hO.2.2.2.2.1
  have hlarge := hO.2.2.2.2.2.2.2.2.2.2.2.2.1
  let Kord : ℝ := |(clockOrdinaryPart_local (G.clockExpression 0)) b| + 1
  have hKord : 0 ≤ Kord := by dsimp [Kord]; positivity
  obtain ⟨η, hη, hmargin⟩ := additiveInnerRoom_exists_uniform_closedBall
    X.threshold (X.threshold + 1) X.angle (by linarith)
    (by linarith [X.threshold_large]) X.angle_positive
  obtain ⟨H, hH, hcoverage⟩ := primary_clock_innerRoom_coverage (D := D)
    (ordFn := chartClock0Ord G) hcl hlow hKord (half_pos X.angle_positive)
    (threshold := X.threshold + 1) T.commonBound (max T.bufferBound T.polylogBound) T.geometry_error
  refine ⟨η, hη, H, ?_, ?_⟩
  · intro e he
    rcases hH e he with ⟨u, hu⟩ | ⟨u, v, huv, heq⟩
    · obtain ⟨t, ht, hteq⟩ := T.logarithm_comparisons u
      exact ⟨t, ht, hu.trans hteq.symm⟩
    · obtain ⟨t, ht, hteq⟩ := T.gap_comparisons u v huv
      exact ⟨t, ht, heq.trans hteq.symm⟩
  intro i sign z hz hr
  have hordball : (T.test i).ordinary.value z ∈
      Metric.ball (complexify b) (additiveOrdRadius X G) := by
    have hw := hlarge ((T.test i).room_ordinary_range hz).2
    exact (fitPlanRoom_inside Pinit
      (additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working)
      (isOpen_additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working)
      (germ_mem_additivePlanRoom hmodel X G word (additiveChartData G) pd Pinit.working) hw).2.2
  have hordgeom : (T.test i).ordinary.value z ∈ additiveGeomOrdDomain X G :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hordball
  have hqord : ‖chartClock0Ord G ((T.test i).ordinary.value z)‖ ≤ Kord :=
    (additiveGeomOrdDomain_subset_target X G hordgeom).2.2.1.le
  have hqeq : chartClock0Val G ((T.test i).input z) =
      (∑ u : Fin m, (P₀.coefficient u : ℂ) *
        flagScales (additiveChartExtension G) ((T.test i).input z) u) +
        chartClock0Ord G ((T.test i).ordinary.value z) := by
    rw [chartClock0Val_eq_sum, hc, complexOrdinaryPart_test_input_local]
    rfl
  obtain ⟨_, hqroom⟩ := hcoverage (additiveChartExtension G) (T.test i).errorFromStart (hrooms i)
    (((hwinner r₀ hc).1.trans hsw).trans (T.test i).side_weight_guard)
    (T.geometry_bound i) ((T.buffer_bound i).trans (le_max_left _ _))
    ((T.polylog_bound i).trans (le_max_right _ _)) (T.errorFromStart_error_le i)
    sign j z (Fin.le_def.mpr hjl) hz hqord hr
  rw [PacketTest.errorFromStart_input, PacketTest.errorFromStart_ordinary, ← hqeq, effectiveLateralSign_of_pos_band (T.test i).geometry hj hz] at hqroom
  exact hmargin sign _ hqroom

/-- The inner optimal polynomial after the outer clock retires.
Source: `06-additive.tex:1279–1384,1436–1450`. -/
def additivePrefix_innerFormalKernel (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp B : ℕ) (p : ℤ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
  fun y => largePrefactorUnit hmodel X G r₀ π uExp vExp (y.1, y.2.2) *
    ∑ r ∈ Finset.range B, ∑ q ∈ Finset.range (binOrderInner X word sign n' p),
      chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y.2.2))
        (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
        invClockQ hmodel X G (y.1, y.2.2) ^ r * invClockInner X G (y.1, y.2.2) ^ q

/-- With finitely many outer degrees, the optimal inner polynomial has a
uniform bound on the early polydiscs. Its extraction therefore has an
exponential envelope on a moving analytic ball, uniformly over the four
inner anchors near the centre. No outer Gevrey proportion is needed.
Source: `06-additive.tex:1279–1384,1436–1450,1534–1550`;
`07-regular.tex:459–509,528–557`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_innerFormalExtract_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hret : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀))))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (uExp vExp B : ℕ) :
    ∃ ρ c K C : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 1 ≤ K ∧ 0 ≤ C ∧
      ∀ x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ p ∈ Finset.Icc (⌊16 * (innerLeadLog G r₀ x₀).re⌋ - 1)
            (⌊16 * (innerLeadLog G r₀ x₀).re⌋ + 2),
          AnalyticOnNhd ℂ (innerLeadLog G r₀)
            (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
          (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖innerLeadLog G r₀ x - innerLeadLog G r₀ x₀‖ ≤ 1 / 64) ∧
          AnalyticOnNhd ℂ
            (paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p)
              (fun _ => 0) j hj α) (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
          ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p)
              (fun _ => 0) j hj α x‖ ≤ K * Real.exp (C * t) := by
  classical
  let P := additiveGeomPresentation hmodel X G
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨Cf, hCf, hformal⟩ := exists_frozenInnerFormalSum_bound X word sign n' π hπ
  let Gf := (X.formal_bound word sign n' π).choose
  have hGf : 0 < Gf := (X.formal_bound word sign n' π).choose_spec.1
  let Fsum : ℝ := ∑ r ∈ Finset.range B,
    (8 / 7 : ℝ) ^ r * (Cf * Gf ^ (r + 1) * (r.factorial : ℝ))
  have hFsum : 0 ≤ Fsum := Finset.sum_nonneg fun r _ => by positivity
  let M₀ := M * Fsum
  have hM₀ : 0 ≤ M₀ := mul_nonneg hM hFsum
  have hwide : ∀ y ∈ additiveGeomMidRoom hmodel X G,
      y ∈ additiveGeomWideRoom hmodel X G := by
    intro y hy
    refine ⟨Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy.1,
      lt_of_le_of_lt hy.2.1 (by norm_num), lt_of_le_of_lt hy.2.2.1 (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hy.2.2.2 (by nlinarith [X.radius_positive])
  have hkernel_an (p : ℤ)
      (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
      (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
      AnalyticAt ℂ
        (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p) y := by
    unfold additivePrefix_innerFormalKernel
    refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
      (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
    exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
      ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
      ((analyticAt_invClockInner hmodel X G hy).pow q))
  have hkernel_bd (p : ℤ)
      (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
      (hmid : (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G)
      (hQ : ‖invClockQ hmodel X G (y.1, y.2.2)‖ ≤ 8 / 7)
      (hq : ‖invClockInner X G (y.1, y.2.2)‖ ≤ 4 / binAnchor p) :
      ‖additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p y‖ ≤ M₀ := by
    have hy := hwide _ hmid
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hζ : ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ ≤ X.radius := by
      exact (show ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ < X.radius by
        simpa only [Metric.mem_ball, dist_zero_right] using hy.2.2.2).le
    have hrbound (r : ℕ) :
        ‖∑ q ∈ Finset.range (binOrderInner X word sign n' p),
          chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y.2.2))
            (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
            invClockQ hmodel X G (y.1, y.2.2) ^ r *
            invClockInner X G (y.1, y.2.2) ^ q‖ ≤
          (8 / 7 : ℝ) ^ r * (Cf * Gf ^ (r + 1) * (r.factorial : ℝ)) := by
      have heq : (∑ q ∈ Finset.range (binOrderInner X word sign n' p),
          chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y.2.2))
            (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
            invClockQ hmodel X G (y.1, y.2.2) ^ r *
            invClockInner X G (y.1, y.2.2) ^ q) =
          invClockQ hmodel X G (y.1, y.2.2) ^ r *
          ∑ q ∈ Finset.range (binOrderInner X word sign n' p),
            chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y.2.2))
              (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
              invClockInner X G (y.1, y.2.2) ^ q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
      rw [heq, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hQ r)
        (hformal r p _ _ _ hζ htarget.1.2 hq) (norm_nonneg _) (by positivity)
    unfold additivePrefix_innerFormalKernel
    rw [norm_mul]
    exact mul_le_mul (hU _ hmid)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => hrbound r))
      (norm_nonneg _) hM
  obtain ⟨ρ, ε, Y, c, hρ, hε, hY, hc', hanchor⟩ :=
    additiveGeom_innerAnchorPolydisc hmodel X G r₀ hc j hret hjs
  obtain ⟨K, C, hK, hC, hextract⟩ :=
    paramExtract_localBall_bound P j hj α ρ ε M₀ Y c hρ hε hM₀ hY hc'
  refine ⟨ρ, c, K, C, hρ, hc', hK, hC, ?_⟩
  intro x₀ hx₀ hord t ht hscales hre p hp
  have hlocal := hanchor t ht x₀ hx₀ hord hscales hre
  refine ⟨?_, fun x hx => (hlocal x hx).2.2.2.1, ?_⟩
  · intro x hx
    have hordx : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hlocal x hx).1
    exact analyticAt_const.add (analyticAt_nodeScaleLog (additiveChartExtension G) _
      (additiveGeomOrdDomain_subset_target X G hordx).1.1.1.1.1)
  apply hextract
    (additivePrefix_innerFormalKernel hmodel X G word sign n' π r₀ uExp vExp B p)
    (fun _ => 0) t x₀ ht
  · intro x hx
    have hordx : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hlocal x hx).1
    exact ⟨hordx, analyticAt_const⟩
  · intro x hx v hearly hv
    obtain ⟨hmid, hQ, hq⟩ := (hlocal x hx).2.2.2.2 p hp v hv hearly
    let y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) :=
      ((P.pointAt j x).1 + v, (0, complexOrdinaryPart x))
    refine ⟨hkernel_an p y (hwide _ hmid), ?_⟩
    exact (hkernel_bd p y hmid hQ hq).trans (le_mul_of_one_le_right hM₀
      (Real.one_le_exp (mul_nonneg hc' ht)))
  · intro x hx u
    exact (hlocal x hx).2.1 u

/-- The rectangular formal kernel with both optimal clock orders frozen.
Source: `06-additive.tex:1279–1384,1436–1450`. -/
def additivePrefix_doubleFormalKernel (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (r₀ : Fin G.primaryCount) (uExp vExp : ℕ) (p p' : ℤ) :
    (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
  fun y => largePrefactorUnit hmodel X G r₀ π uExp vExp (y.1, y.2.2) *
    ∑ r ∈ Finset.range (binOrderOuter X G word sign n' p),
      ∑ q ∈ Finset.range (binOrderInner X word sign n' p'),
        chargeSeries (fun κ => X.formal word sign n' π r q κ (chartBoundedOrd G y.2.2))
          (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
          invClockQ hmodel X G (y.1, y.2.2) ^ r * invClockInner X G (y.1, y.2.2) ^ q

/-- When the outer formal cutoff satisfies its Gevrey cap, both frozen optimal sums have
a uniform bound on the early polydiscs. Their extractions have a common exponential
envelope on a moving analytic ball, uniformly over all sixteen nearby anchor pairs.
Source: `06-additive.tex:1279–1384,1436–1450,1534–1550`;
`07-regular.tex:459–509,528–557`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_doubleFormalExtract_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjsQ : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hjsq : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀))))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (hcap : (X.formal_bound word sign n' π).choose * propOuter X G word sign n' ≤ 1 / 8)
    (uExp vExp : ℕ) :
    ∃ ρ c K C : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 1 ≤ K ∧ 0 ≤ C ∧
      ∀ x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x₀).re⌋ - 1)
            (⌊16 * (outerLeadLog hmodel G x₀).re⌋ + 2),
          ∀ p' ∈ Finset.Icc (⌊16 * (innerLeadLog G r₀ x₀).re⌋ - 1)
              (⌊16 * (innerLeadLog G r₀ x₀).re⌋ + 2),
            AnalyticOnNhd ℂ (outerLeadLog hmodel G)
              (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
            AnalyticOnNhd ℂ (innerLeadLog G r₀)
              (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
            (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
              ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ 1 / 64) ∧
            (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
              ‖innerLeadLog G r₀ x - innerLeadLog G r₀ x₀‖ ≤ 1 / 64) ∧
            AnalyticOnNhd ℂ
              (paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p')
                (fun _ => 0) j hj α) (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
            ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
              ‖paramExtract (additiveGeomPresentation hmodel X G)
                (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p')
                (fun _ => 0) j hj α x‖ ≤ K * Real.exp (C * t) := by
  classical
  let P := additiveGeomPresentation hmodel X G
  obtain ⟨M, hM, hU⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  obtain ⟨Cf, hCf, hformal⟩ := exists_frozenDoubleFormalSum_bound X G word sign n' π hπ hcap
  let M₀ := M * Cf
  have hM₀ : 0 ≤ M₀ := mul_nonneg hM (by linarith)
  have hwide : ∀ y ∈ additiveGeomMidRoom hmodel X G,
      y ∈ additiveGeomWideRoom hmodel X G := by
    intro y hy
    refine ⟨Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hy.1,
      lt_of_le_of_lt hy.2.1 (by norm_num), lt_of_le_of_lt hy.2.2.1 (by norm_num), ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hy.2.2.2 (by nlinarith [X.radius_positive])
  have hkernel_an (p p' : ℤ)
      (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
      (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
      AnalyticAt ℂ
        (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p') y := by
    unfold additivePrefix_doubleFormalKernel
    refine (analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp hy).mul
      (Finset.analyticAt_fun_sum _ fun r _ => Finset.analyticAt_fun_sum _ fun q _ => ?_)
    exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π r q y hy).mul
      ((analyticAt_invClockQ hmodel X G hy).pow r)).mul
      ((analyticAt_invClockInner hmodel X G hy).pow q))
  have hkernel_bd (p p' : ℤ)
      (y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n))
      (hmid : (y.1, y.2.2) ∈ additiveGeomMidRoom hmodel X G)
      (hQ : ‖invClockQ hmodel X G (y.1, y.2.2)‖ ≤ 4 / binAnchor p)
      (hq : ‖invClockInner X G (y.1, y.2.2)‖ ≤ 4 / binAnchor p') :
      ‖additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p' y‖ ≤ M₀ := by
    have hy := hwide _ hmid
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hζ : ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ ≤ X.radius := by
      exact (show ‖additiveSmallArgs hmodel X G (y.1, y.2.2)‖ < X.radius by
        simpa only [Metric.mem_ball, dist_zero_right] using hy.2.2.2).le
    unfold additivePrefix_doubleFormalKernel
    rw [norm_mul]
    exact mul_le_mul (hU _ hmid)
      (hformal p p' _ _ _ _ hζ htarget.1.2 hQ hq) (norm_nonneg _) hM
  obtain ⟨ρ, ε, Y, c, hρ, hε, hY, hc', hanchor⟩ :=
    additiveGeom_doubleAnchorPolydisc hmodel X G r₀ hc j hjsQ hjsq
  obtain ⟨K, C, hK, hC, hextract⟩ :=
    paramExtract_localBall_bound P j hj α ρ ε M₀ Y c hρ hε hM₀ hY hc'
  refine ⟨ρ, c, K, C, hρ, hc', hK, hC, ?_⟩
  intro x₀ hx₀ hord t ht hscales hre p hp p' hp'
  have hlocal := hanchor t ht x₀ hx₀ hord hscales hre
  refine ⟨?_, ?_, fun x hx => (hlocal x hx).2.2.1,
    fun x hx => (hlocal x hx).2.2.2.1, ?_⟩
  · intro x hx
    have hordx : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hlocal x hx).1
    exact analyticAt_const.add (analyticAt_nodeScaleLog (additiveChartExtension G) _
      (additiveGeomOrdDomain_subset_target X G hordx).1.1.1.1.1)
  · intro x hx
    have hordx : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hlocal x hx).1
    exact analyticAt_const.add (analyticAt_nodeScaleLog (additiveChartExtension G) _
      (additiveGeomOrdDomain_subset_target X G hordx).1.1.1.1.1)
  apply hextract
    (additivePrefix_doubleFormalKernel hmodel X G word sign n' π r₀ uExp vExp p p')
    (fun _ => 0) t x₀ ht
  · intro x hx
    have hordx : complexOrdinaryPart x ∈ additiveGeomOrdDomain X G :=
      Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) (hlocal x hx).1
    exact ⟨hordx, analyticAt_const⟩
  · intro x hx v hearly hv
    obtain ⟨hmid, hQ, hq⟩ := (hlocal x hx).2.2.2.2 p hp p' hp' v hv hearly
    let y : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) :=
      ((P.pointAt j x).1 + v, (0, complexOrdinaryPart x))
    refine ⟨hkernel_an p p' y (hwide _ hmid), ?_⟩
    exact (hkernel_bd p p' y hmid hQ hq).trans (le_mul_of_one_le_right hM₀
      (Real.one_le_exp (mul_nonneg hc' ht)))
  · intro x hx u
    exact (hlocal x hx).2.1 u

/-- Frozen outer fringe extractions for a primary inner clock on ready bands.
The threshold supplies the uniform inner-room margin, and the prefix domain
supplies the strict outer-anchor separation.
Source: `06-additive.tex:1209–1300,1436–1450`; `07-regular.tex:528–557`. -/
theorem additivePrefix_primaryOuterExtract_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : Fin m) (α : Space j.val) (hj : 0 < j.val)
    (hjmin : j.val ≤ min (primaryLead (G.primary r₀)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r₀)))))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (uExp vExp : ℕ) :
    ∃ ρ c K C : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 1 ≤ K ∧ 0 ≤ C ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G ((T.test i).input z)).re⌋ - 1)
            (⌊16 * (outerLeadLog hmodel G ((T.test i).input z)).re⌋ + 2),
          AnalyticOnNhd ℂ (outerLeadLog hmodel G)
            (Metric.ball ((T.test i).input z) (ρ * Real.exp (-(c * t)))) ∧
          (∀ x ∈ Metric.ball ((T.test i).input z) (ρ * Real.exp (-(c * t))),
            ‖outerLeadLog hmodel G x - outerLeadLog hmodel G ((T.test i).input z)‖ ≤ 1 / 64) ∧
          AnalyticOnNhd ℂ
            (paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst p)
              (chartClock0Val G) j.val j.isLt.le α)
            (Metric.ball ((T.test i).input z) (ρ * Real.exp (-(c * t)))) ∧
          ∀ x ∈ Metric.ball ((T.test i).input z) (ρ * Real.exp (-(c * t))),
            ‖paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst p)
              (chartClock0Val G) j.val j.isLt.le α x‖ ≤ K * Real.exp (C * t) := by
  classical
  have hjl := hjmin.trans (Nat.min_le_left _ _)
  have hjr := hjmin.trans (Nat.min_le_right _ _)
  have hjs : j.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
    by_cases hsl : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) <
        (primaryLead (G.primary r₀)).val
    · exact hjr.trans_eq ((inner_retirement_order_local hmodel G hc).2.2.2.2 hsl)
    · exact hjl.trans (not_lt.mp hsl)
  obtain ⟨η, hη, H, hH, hmargin⟩ :=
    additivePrefix_primaryInnerMargin hmodel X G word R O hO T hrooms r₀ hc j hj hjl
  obtain ⟨L, hL, hmotion⟩ := chartClock0Val_lipschitz_retained X G j.val (by
    intro u hu
    rw [hc, clockCoefficients_local]
    exact (Classical.choose_spec (G.primary r₀).positive_leading).2 u
      (Fin.lt_def.mpr (hu.trans_le hjl)))
  obtain ⟨M, hM, hMbd⟩ := exists_largePrefactorUnit_bound hmodel X G r₀ π uExp vExp
  have hUan : ∀ y ∈ additiveGeomWideRoom hmodel X G,
      AnalyticAt ℂ (largePrefactorUnit hmodel X G r₀ π uExp vExp) y := by
    intro y hy
    have hemb : AnalyticAt ℂ
        (fun y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => (y.1, ((0 : ℂ), y.2))) y :=
      analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
    have hlift := analyticAt_largePrefactorUnit hmodel X G r₀ π uExp vExp
      (y := (y.1, ((0 : ℂ), y.2))) hy
    exact analyticAt_comp_of
      (f := fun y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => (y.1, ((0 : ℂ), y.2)))
      (g := fun y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        largePrefactorUnit hmodel X G r₀ π uExp vExp (y.1, y.2.2)) hemb hlift
  obtain ⟨ρ, c, K, C, hρ, hc', hK, hC, hextract⟩ :=
    additivePrefix_outerFringeExtract_bound hmodel X G word sign n' π hπ j.val j.isLt.le α hjs
      (fun r0 h => by rw [hc] at h; cases h; exact hjr)
      (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst (chartClock0Val G)
      M L η hM hL hη hUan hMbd (fun _ _ _ => analyticAt_fst)
      (fun x hx => analyticAt_chartClock0Val G (additiveGeomOrdDomain_subset_target X G hx).1.1)
      (fun _ => rfl) hmotion
  refine ⟨ρ, c, K, C, hρ, hc', hK, hC, H, hH, ?_⟩
  intro i z hz hr hx t ht hscales hre p hp
  have hx' := hx
  unfold additivePrefixDomain at hx'
  rw [hc] at hx'
  dsimp only at hx'
  rw [ite_eq_left hjmin] at hx'
  have hqnorm : 1 < ‖chartClock0Val G ((T.test i).input z)‖ :=
    (X.threshold_large.trans hx'.2.1.1).trans_le (Complex.re_le_norm _)
  have houter : 0 ≤ (outerLeadLog hmodel G ((T.test i).input z)).re := by
    have he : Real.exp 0 < Real.exp (outerLeadLog hmodel G ((T.test i).input z)).re := by
      rw [Real.exp_zero]
      linarith [hx'.2.2.2.1]
    exact (Real.exp_lt_exp.mp he).le
  exact hextract t ht ((T.test i).input z) hx'.1
    (additivePrefix_plan_input_ordinaryBall hmodel X G word R O hO (T.test i) sign j z hz)
    hscales hre houter hx'.2.2.2.1 (hmargin i sign z hz hr) hx'.2.2.2.2 p hp

/-- Frozen outer fringe extractions for an ordinary inner clock. The ordinary
target room already supplies a uniform inner-room margin, without a threshold.
Source: `06-additive.tex:1209–1300,1385–1450`; `07-regular.tex:528–557`. -/
theorem additivePrefix_ordinaryOuterExtract_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {v₀ : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n') (vExp : ℕ) :
    ∃ ρ c K C : ℝ, 0 < ρ ∧ 0 ≤ c ∧ 1 ≤ K ∧ 0 ≤ C ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ p ∈ Finset.Icc (⌊16 * (outerLeadLog hmodel G x₀).re⌋ - 1)
            (⌊16 * (outerLeadLog hmodel G x₀).re⌋ + 2),
          AnalyticOnNhd ℂ (outerLeadLog hmodel G)
            (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
          (∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ ≤ 1 / 64) ∧
          AnalyticOnNhd ℂ
            (paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (boundedFringePrefactorUnit hmodel X G π vExp)
                (fun y => chartClock0Ord G y.2) p) (fun _ => 0) j hj α)
            (Metric.ball x₀ (ρ * Real.exp (-(c * t)))) ∧
          ∀ x ∈ Metric.ball x₀ (ρ * Real.exp (-(c * t))),
            ‖paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (boundedFringePrefactorUnit hmodel X G π vExp)
                (fun y => chartClock0Ord G y.2) p) (fun _ => 0) j hj α x‖ ≤ K * Real.exp (C * t) := by
  classical
  obtain ⟨hv, _, _⟩ := ordinary_innerClock_mem_innerRoom X G hc D.ordinary_contains
  let Tq := (X.threshold + v₀.value b) / 2
  obtain ⟨η, hη, hmargin⟩ := additiveInnerRoom_exists_uniform_closedBall X.threshold Tq X.angle
    (by dsimp [Tq]; linarith) (by dsimp [Tq]; linarith [X.threshold_large]) X.angle_positive
  have hqmargin : ∀ w ∈ additiveGeomOrdDomain X G,
      Metric.closedBall (chartClock0Ord G w) η ⊆ additiveInnerRoom X.threshold X.angle sign := by
    intro w hw
    have hord := (additiveGeomOrdDomain_subset_target X G hw).2.2.2.2
    rw [hc] at hord
    have hre : 0 < (chartClock0Ord G w).re := by
      dsimp only at hord
      linarith [X.threshold_large]
    have him : |(chartClock0Ord G w).im| < (X.angle / 2) * (chartClock0Ord G w).re :=
      hord.2.1.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hre.le)
    apply hmargin sign _
    refine ⟨hord.1, ?_⟩
    have habs := abs_lt.mp him
    cases sign <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith
  obtain ⟨L, hL, hmotion⟩ := chartClock0Val_lipschitz_retained X G j (by
    intro u hu
    rw [hc, clockCoefficients_local]
    rfl)
  simp_rw [chartClock0Val_ordinary G hc] at hmotion
  obtain ⟨M, hM, hMbd⟩ := exists_boundedFringePrefactorUnit_bound hmodel X G hc π vExp
  have hUan : ∀ y ∈ additiveGeomWideRoom hmodel X G,
      AnalyticAt ℂ (boundedFringePrefactorUnit hmodel X G π vExp) y := by
    intro y hy
    have htarget := additiveGeomOrdDomain_subset_target X G hy.1
    have hqv : AnalyticAt ℂ
        (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n => chartClock0Ord G z.2) y :=
      analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_chartClock0Ord G htarget.1.1.1.1.2)
    have hslit := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hy.1).2
    have hθ := analyticAt_additiveThetaQ hmodel X G hy.1
    have hlog : AnalyticAt ℂ (fun z => Complex.log (1 + additiveThetaQ hmodel G z)) y :=
      (analyticAt_const.add hθ).clog
        (slitPlane_one_add_of_norm_lt_half (hy.2.1.trans (by norm_num)))
    have hbg : AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n =>
        (additiveChartExtension G).background z.2 (additiveOuterLeadNode hmodel G)) y :=
      analyticAt_comp_of (analyticAt_snd (p := y))
        ((additiveChartExtension G).background_analytic _ _ htarget.1.1.1.1.1)
    exact ((((hqv.cpow analyticAt_const hslit).mul ((hqv.clog hslit).pow π.2.2.1)).mul
      ((analyticAt_const.mul hlog).cexp)).mul (((analyticAt_const.add hbg).add hlog).pow vExp))
  obtain ⟨ρ, c, K, C, hρ, hc', hK, hC, hextract⟩ :=
    additivePrefix_outerFringeExtract_bound hmodel X G word sign n' π hπ j hj α hjs
      (fun r0 h => by rw [hc] at h; cases h)
      (boundedFringePrefactorUnit hmodel X G π vExp) (fun y => chartClock0Ord G y.2) (fun _ => 0)
      M L η hM hL hη hUan hMbd
      (fun z w hw => analyticAt_comp_of (f := Prod.snd) (g := chartClock0Ord G)
        (analyticAt_snd (p := (z, w)))
        (analyticAt_chartClock0Ord G (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.2))
      (fun _ _ => analyticAt_const) (fun x => (chartClock0Val_ordinary G hc x).symm) hmotion
  refine ⟨ρ, c, K, C, hρ, hc', hK, hC, ?_⟩
  intro x₀ hx₀ hord t ht hscales hre p hp
  have hx := hx₀
  unfold additivePrefixDomain at hx
  rw [hc] at hx
  dsimp only at hx
  rw [ite_eq_left hjs] at hx
  change x₀ ∈ (additiveGeomPresentation hmodel X G).extractDomain j ∧
    (‖chartClock0Val G x₀‖ < (1 / 2) * Real.exp (outerLeadLog hmodel G x₀).re ∧
      additiveRatioMargin hmodel X G j x₀) at hx
  rw [chartClock0Val_ordinary G hc] at hx
  have hordgeom : complexOrdinaryPart x₀ ∈ additiveGeomOrdDomain X G :=
    Metric.ball_subset_ball (by linarith [additiveOrdRadius_pos X G]) hord
  have hqin := (ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hordgeom).1
  have hqnorm : 1 < ‖chartClock0Ord G (complexOrdinaryPart x₀)‖ :=
    (X.threshold_large.trans hqin.1).trans_le (Complex.re_le_norm _)
  have houter : 0 ≤ (outerLeadLog hmodel G x₀).re := by
    have he : Real.exp 0 < Real.exp (outerLeadLog hmodel G x₀).re := by
      rw [Real.exp_zero]
      linarith [hx.2.1]
    exact (Real.exp_lt_exp.mp he).le
  exact hextract t ht x₀ hx.1 hord hscales hre houter hx.2.1
    (hqmargin _ hordgeom) hx.2.2 p hp

/-- Each frozen prefactor summand in the primary outer-bin branch has
an affine logarithmic jet bound. Intersect the coefficient balls with the
shifted ordinary-factor balls before applying the smooth bin estimate.
Source: `06-additive.tex:1209–1300,1436–1450,1534–1550`;
`07-regular.tex:459–477,528–557`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_primaryOuterBin_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : Fin m) (α : Space j.val) (hj : 0 < j.val)
    (hjmin : j.val ≤ min (primaryLead (G.primary r₀)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r₀)))))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (uExp vExp : ℕ) (ν : Space m) (f : ComplexSpace n → ℂ)
    (hf : AnalyticOnNhd ℂ f (additiveGeomOrdDomain X G)) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (fun x => ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
              (flagShiftFrom (additiveChartExtension G) j.val ν x * f (complexOrdinaryPart x) *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                    (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst p)
                  (chartClock0Val G) j.val j.isLt.le α x))
            ((T.test i).input z)) ≤ A + B * t := by
  classical
  obtain ⟨ρ₀, c₀, K₀, C₀, hρ₀, hc₀, hK₀, hC₀, H, hH, hcoeff⟩ :=
    additivePrefix_primaryOuterExtract_bound hmodel X G word R O hO T hrooms
      r₀ hc sign j α hj hjmin n' π hπ uExp vExp
  obtain ⟨ρ₁, c₁, K₁, C₁, hρ₁, hc₁, hK₁, hC₁, hpre⟩ :=
    shiftedOrdinary_exists_analytic_ball_bound hmodel X G j.val ν f hf
  let ρ := min ρ₀ ρ₁
  let c := max c₀ c₁
  have hρ : 0 < ρ := lt_min hρ₀ hρ₁
  have hc' : 0 ≤ c := hc₀.trans (le_max_left _ _)
  obtain ⟨A, B, hA, hB, hbin⟩ :=
    binWindow_logPlusNorm_bound_of_analytic_balls N ρ (K₁ * K₀) c (C₁ + C₀)
      hρ (one_le_mul_of_one_le_of_one_le hK₁ hK₀) hc' (add_nonneg hC₁ hC₀)
  refine ⟨A, B, hA, hB, H, hH, ?_⟩
  intro i z hz hr hx t ht hscales hre w hw
  let x₀ := (T.test i).input z
  let U := Metric.ball x₀ (ρ * Real.exp (-(c * t)))
  have hsub₀ : U ⊆ Metric.ball x₀ (ρ₀ * Real.exp (-(c₀ * t))) := by
    apply Metric.ball_subset_ball
    exact mul_le_mul (min_le_left _ _)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)))
      (Real.exp_nonneg _) hρ₀.le
  have hsub₁ : U ⊆ Metric.ball x₀ (ρ₁ * Real.exp (-(c₁ * t))) := by
    apply Metric.ball_subset_ball
    exact mul_le_mul (min_le_right _ _)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)))
      (Real.exp_nonneg _) hρ₁.le
  have hP := hpre x₀
    (additivePrefix_plan_input_ordinaryBall hmodel X G word R O hO (T.test i) sign j z hz)
    t ht (fun l hl => hscales l (Fin.le_def.mpr hl))
      (fun l hl => hre l (Fin.le_def.mpr hl))
  have hF := hcoeff i z hz hr hx t ht hscales hre
  let L : ComplexSpace (n + k) → ℂ := fun x => (16 : ℂ) * outerLeadLog hmodel G x
  have hLre (x) : (L x).re = 16 * (outerLeadLog hmodel G x).re := by
    simp [L, Complex.mul_re]
  let p₀ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋
  have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
    simp only [Finset.mem_Icc]; omega
  have hF₀ := hF p₀ hp₀
  have hresult : logPlusNorm (complexIndependentJet w
      (fun x => ∑ᶠ p : ℤ, (binBump ((L x).re - p) : ℂ) *
        (flagShiftFrom (additiveChartExtension G) j.val ν x * f (complexOrdinaryPart x) *
          paramExtract (additiveGeomPresentation hmodel X G)
            (additivePrefix_outerFringeKernel hmodel X G word sign n' π
              (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst p)
            (chartClock0Val G) j.val j.isLt.le α x)) x₀) ≤ A + B * t := by
    apply hbin (n + k) L _ x₀ t ht
    · intro x hxU
      exact analyticAt_const.mul (hF₀.1 x (hsub₀ hxU))
    · intro x hxU
      calc
        ‖L x - L x₀‖ = 16 * ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ := by
          dsimp [L]
          rw [← mul_sub, norm_mul]
          norm_num
        _ ≤ 16 * (1 / 64) :=
          mul_le_mul_of_nonneg_left (hF₀.2.1 x (hsub₀ hxU)) (by norm_num)
        _ ≤ 1 := by norm_num
    · intro p hp
      have hp' : p ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
        simpa only [hLre] using hp
      have hFp := hF p hp'
      refine ⟨(hP.1.mono hsub₁).mul (hFp.2.2.1.mono hsub₀), ?_⟩
      intro x hxU
      calc
        ‖flagShiftFrom (additiveChartExtension G) j.val ν x * f (complexOrdinaryPart x) *
            paramExtract (additiveGeomPresentation hmodel X G)
              (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                (largePrefactorUnit hmodel X G r₀ π uExp vExp) Prod.fst p)
              (chartClock0Val G) j.val j.isLt.le α x‖ = _ := norm_mul _ _
        _ ≤ (K₁ * Real.exp (C₁ * t)) * (K₀ * Real.exp (C₀ * t)) :=
          mul_le_mul (hP.2 x (hsub₁ hxU)) (hFp.2.2.2 x (hsub₀ hxU))
            (norm_nonneg _) (by positivity)
        _ = (K₁ * K₀) * Real.exp ((C₁ + C₀) * t) := by
          rw [add_mul, Real.exp_add]
          ring
    · exact hw
  simpa only [hLre] using hresult

/-- Each prefactor summand of the ordinary-clock outer-bin branch has
an affine logarithmic jet bound. The ordinary target supplies its room
margin, so the estimate needs no additional readiness threshold.
Source: `06-additive.tex:1209–1300,1385–1450,1534–1550`;
`07-regular.tex:459–477`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_ordinaryOuterBin_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {v₀ : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (hπ : π ∈ X.prefactors word sign n')
    (vExp : ℕ) (ν : Space m) (f : ComplexSpace n → ℂ)
    (hf : AnalyticOnNhd ℂ f (additiveGeomOrdDomain X G)) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (fun x => ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
              (flagShiftFrom (additiveChartExtension G) j ν x * f (complexOrdinaryPart x) *
                paramExtract (additiveGeomPresentation hmodel X G)
                  (additivePrefix_outerFringeKernel hmodel X G word sign n' π
                    (boundedFringePrefactorUnit hmodel X G π vExp)
                    (fun y => chartClock0Ord G y.2) p) (fun _ => 0) j hj α x)) x₀) ≤ A + B * t := by
  classical
  obtain ⟨ρ₀, c₀, K₀, C₀, hρ₀, hc₀, hK₀, hC₀, hcoeff⟩ :=
    additivePrefix_ordinaryOuterExtract_bound hmodel X G word hc sign j hj α hjs n' π hπ vExp
  obtain ⟨ρ₁, c₁, K₁, C₁, hρ₁, hc₁, hK₁, hC₁, hpre⟩ :=
    shiftedOrdinary_exists_analytic_ball_bound hmodel X G j ν f hf
  obtain ⟨A, B, hA, hB, hbin⟩ :=
    binWindow_product_logPlusNorm_bound_of_analytic_balls N ρ₀ ρ₁ K₀ K₁ c₀ c₁ C₀ C₁
      hρ₀ hρ₁ hK₀ hK₁ hc₀ hc₁ hC₀ hC₁
  refine ⟨A, B, hA, hB, ?_⟩
  intro x₀ hx hord t ht hscales hre w hw
  have hF := hcoeff x₀ hx hord t ht hscales hre
  have hP := hpre x₀ hord t ht hscales hre
  let L : ComplexSpace (n + k) → ℂ := fun x => (16 : ℂ) * outerLeadLog hmodel G x
  have hLre (x) : (L x).re = 16 * (outerLeadLog hmodel G x).re := by
    simp [L, Complex.mul_re]
  let p₀ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋
  have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
    simp only [Finset.mem_Icc]; omega
  have hF₀ := hF p₀ hp₀
  have hresult : logPlusNorm (complexIndependentJet w
      (fun x => ∑ᶠ p : ℤ, (binBump ((L x).re - p) : ℂ) *
        (flagShiftFrom (additiveChartExtension G) j ν x * f (complexOrdinaryPart x) *
          paramExtract (additiveGeomPresentation hmodel X G)
            (additivePrefix_outerFringeKernel hmodel X G word sign n' π
              (boundedFringePrefactorUnit hmodel X G π vExp)
              (fun y => chartClock0Ord G y.2) p) (fun _ => 0) j hj α x)) x₀) ≤ A + B * t := by
    apply hbin (n + k) L _ _ x₀ t ht
    · intro x hxball
      exact analyticAt_const.mul (hF₀.1 x hxball)
    · intro x hxball
      calc
        ‖L x - L x₀‖ = 16 * ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ := by
          dsimp [L]
          rw [← mul_sub, norm_mul]
          norm_num
        _ ≤ 16 * (1 / 64) :=
          mul_le_mul_of_nonneg_left (hF₀.2.1 x hxball) (by norm_num)
        _ ≤ 1 := by norm_num
    · exact hP.1
    · exact hP.2
    · intro p hp
      have hp' : p ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
        simpa only [hLre] using hp
      have hFp := hF p hp'
      exact ⟨hFp.2.2.1, hFp.2.2.2⟩
    · exact hw
  simpa only [hLre] using hresult

/-- The finite ordinary-clock prefactor family shares one bin estimate.
The coefficient balls and ordinary-factor balls are chosen separately for
each prefactor and logarithm choice, then intersected before differentiating
their sum. No readiness threshold is needed for an ordinary inner clock.
Source: `06-additive.tex:1209–1300,1385–1450,1534–1550`;
`07-regular.tex:459–477`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_ordinaryWeightedScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    {v₀ : BoundedOrdinaryInput D.ordinaryDomain} (hc : G.clockExpression 0 = .ordinary v₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j hj α) x₀) ≤ A + B * t := by
  classical
  let n' := additiveCharge hmodel G α
  let I := Σ π : {π // π ∈ X.prefactors word sign n'},
    Fin π.val.2.2.2 → Option (Fin m)
  let ν (e : I) := boundedPrefactorShift hmodel X G n' e.1.val.2.1 e.2
  let α' (e : I) := α - restrictSpacePrefix j hj (ν e)
  let f (e : I) := boundedPrefactorOrd hmodel X G n' e.1.val.2.1 e.2
  let pref (e : I) (x : ComplexSpace (n + k)) :=
    flagShiftFrom (additiveChartExtension G) j (ν e) x * f e (complexOrdinaryPart x)
  let term (e : I) (p : ℤ) := paramExtract (additiveGeomPresentation hmodel X G)
    (additivePrefix_outerFringeKernel hmodel X G word sign n' e.1.val
      (boundedFringePrefactorUnit hmodel X G e.1.val (logChoiceUnitCount e.2))
      (fun y => chartClock0Ord G y.2) p) (fun _ => 0) j hj (α' e)
  choose ρ₀ c₀ K₀ C₀ hρ₀ hc₀ hK₀ hC₀ hcoeff using fun e : I =>
    additivePrefix_ordinaryOuterExtract_bound hmodel X G word hc sign j hj (α' e) hjs
      n' e.1.val e.1.property (logChoiceUnitCount e.2)
  choose ρ₁ c₁ K₁ C₁ hρ₁ hc₁ hK₁ hC₁ hpre using fun e : I =>
    shiftedOrdinary_exists_analytic_ball_bound hmodel X G j (ν e) (f e)
      (analyticOnNhd_boundedPrefactorOrd hmodel X G n' e.1.val.2.1 e.2)
  obtain ⟨A, B, hA, hB, hbin⟩ :=
    binWindow_finite_product_logPlusNorm_bound N ρ₀ ρ₁ K₀ K₁ c₀ c₁ C₀ C₁
      hρ₀ hρ₁ hK₀ hK₁ hc₀ hc₁ hC₀ hC₁
  let L : ComplexSpace (n + k) → ℂ := fun x => (16 : ℂ) * outerLeadLog hmodel G x
  have hLre (x) : (L x).re = 16 * (outerLeadLog hmodel G x).re := by
    simp [L, Complex.mul_re]
  have hfun : additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ᶠ p : ℤ, (binBump ((L x).re - p) : ℂ) *
        ∑ e : I, pref e x * term e p x := by
    funext x
    simp only [additivePrefixValue, hc, if_pos hjs, hLre]
    apply finsum_congr
    intro p
    congr 1
    symm
    dsimp only [I, pref, term, ν, α', f, n', additivePrefix_outerFringeKernel]
    rw [Fintype.sum_sigma]
    symm
    exact Finset.sum_subtype (X.prefactors word sign (additiveCharge hmodel G α))
      (fun _ => Iff.rfl) _
  refine ⟨A, B, hA, hB, ?_⟩
  intro x₀ hx hord t ht hscales hre w hw
  rw [hfun]
  apply hbin (n + k) L pref term x₀ t ht ?_ w hw
  intro e
  have hF := hcoeff e x₀ hx hord t ht hscales hre
  have hP := hpre e x₀ hord t ht hscales hre
  let p₀ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋
  have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
    simp only [Finset.mem_Icc]; omega
  have hF₀ := hF p₀ hp₀
  refine ⟨?_, ?_, hP.1, hP.2, ?_⟩
  · intro x hxball
    exact analyticAt_const.mul (hF₀.1 x hxball)
  · intro x hxball
    calc
      ‖L x - L x₀‖ = 16 * ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ := by
        dsimp [L]
        rw [← mul_sub, norm_mul]
        norm_num
      _ ≤ 16 * (1 / 64) :=
        mul_le_mul_of_nonneg_left (hF₀.2.1 x hxball) (by norm_num)
      _ ≤ 1 := by norm_num
  · intro p hp
    have hp' : p ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
      simpa only [hLre] using hp
    have hFp := hF p hp'
    exact ⟨hFp.2.2.1, hFp.2.2.2⟩

/-- After outer retirement, the finite primary-clock prefactor family
shares one optimal inner-bin estimate. The outer truncation degree is fixed
for each prefactor and matching exponent.
Source: `06-additive.tex:1279–1384,1436–1450,1534–1550`;
`07-regular.tex:459–509`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_innerWeightedScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjl : (primaryLead (G.primary r₀)).val < j)
    (hret : flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j)
    (hjs : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀)))) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j hj α) x₀) ≤ A + B * t := by
  classical
  let n' := additiveCharge hmodel G α
  let P := additiveGeomPresentation hmodel X G
  let I := Σ π : {π // π ∈ X.prefactors word sign n'},
    (Fin π.val.2.2.1 → Option (Fin m)) × (Fin π.val.2.2.2 → Option (Fin m))
  let ν (e : I) := largePrefactorShift hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let α' (e : I) := α - restrictSpacePrefix j hj (ν e)
  let outerDegree (e : I) := matchesBoundAux P j hj (α' e) j + 1
  let f (e : I) := largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let pref (e : I) (x : ComplexSpace (n + k)) :=
    flagShiftFrom (additiveChartExtension G) j (ν e) x * f e (complexOrdinaryPart x)
  let term (e : I) (p : ℤ) := paramExtract P
    (additivePrefix_innerFormalKernel hmodel X G word sign n' e.1.val r₀
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (outerDegree e) p)
      (fun _ => 0) j hj (α' e)
  choose ρ₀ c₀ K₀ C₀ hρ₀ hc₀ hK₀ hC₀ hcoeff using fun e : I =>
    additivePrefix_innerFormalExtract_bound hmodel X G word r₀ hc sign j hj (α' e) hret hjs
      n' e.1.val e.1.property (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) (outerDegree e)
  choose ρ₁ c₁ K₁ C₁ hρ₁ hc₁ hK₁ hC₁ hpre using fun e : I =>
    shiftedOrdinary_exists_analytic_ball_bound hmodel X G j (ν e) (f e)
      (analyticOnNhd_largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2)
  obtain ⟨A, B, hA, hB, hbin⟩ :=
    binWindow_finite_product_logPlusNorm_bound N ρ₀ ρ₁ K₀ K₁ c₀ c₁ C₀ C₁
      hρ₀ hρ₁ hK₀ hK₁ hc₀ hc₁ hC₀ hC₁
  let L : ComplexSpace (n + k) → ℂ := fun x => (16 : ℂ) * innerLeadLog G r₀ x
  have hLre (x) : (L x).re = 16 * (innerLeadLog G r₀ x).re := by
    simp [L, Complex.mul_re]
  have hfun : additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ᶠ p : ℤ, (binBump ((L x).re - p) : ℂ) *
        ∑ e : I, pref e x * term e p x := by
    funext x
    have hfirst : ¬ j ≤ min (primaryLead (G.primary r₀)).val
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r₀)))) := by omega
    have hdouble : ¬ ((primaryLead (G.primary r₀)).val < j ∧
        j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) := by omega
    have hbefore : ¬ j ≤ (primaryLead (G.primary r₀)).val := by omega
    simp only [additivePrefixValue, hc, if_neg hfirst, if_neg hdouble,
      if_neg hbefore, if_pos hjs, hLre]
    apply finsum_congr
    intro p
    congr 1
    symm
    dsimp only [I, pref, term, ν, α', f, n', P, outerDegree,
      additivePrefix_innerFormalKernel]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    symm
    exact Finset.sum_subtype (X.prefactors word sign (additiveCharge hmodel G α))
      (fun _ => Iff.rfl) _
  refine ⟨A, B, hA, hB, ?_⟩
  intro x₀ hx hord t ht hscales hre w hw
  rw [hfun]
  apply hbin (n + k) L pref term x₀ t ht ?_ w hw
  intro e
  have hF := hcoeff e x₀
    (additivePrefixDomain_subset_extractDomain hmodel X G sign j hx) hord t ht hscales hre
  have hP := hpre e x₀ hord t ht hscales hre
  let p₀ : ℤ := ⌊16 * (innerLeadLog G r₀ x₀).re⌋
  have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
    simp only [Finset.mem_Icc]; omega
  have hF₀ := hF p₀ hp₀
  refine ⟨?_, ?_, hP.1, hP.2, ?_⟩
  · intro x hxball
    exact analyticAt_const.mul (hF₀.1 x hxball)
  · intro x hxball
    calc
      ‖L x - L x₀‖ = 16 * ‖innerLeadLog G r₀ x - innerLeadLog G r₀ x₀‖ := by
        dsimp [L]
        rw [← mul_sub, norm_mul]
        norm_num
      _ ≤ 16 * (1 / 64) :=
        mul_le_mul_of_nonneg_left (hF₀.2.1 x hxball) (by norm_num)
      _ ≤ 1 := by norm_num
  · intro p hp
    have hp' : p ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
      simpa only [hLre] using hp
    have hFp := hF p hp'
    exact ⟨hFp.2.2.1, hFp.2.2.2⟩

/-- Before the inner leading node retires, all primary-clock prefactors
share one outer-bin estimate. The common threshold is the concatenation
of the finitely many thresholds for their coefficient balls.
Source: `06-additive.tex:1209–1300,1436–1450,1534–1550`;
`07-regular.tex:459–477,528–557`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_primaryOuterWeightedScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : Fin m) (α : Space j.val) (hj : 0 < j.val)
    (hjmin : j.val ≤ min (primaryLead (G.primary r₀)).val
      (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
        F.coefficient (primaryLead (G.primary r₀))))) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
            ((T.test i).input z)) ≤ A + B * t := by
  classical
  let n' := additiveCharge hmodel G α
  let I := Σ π : {π // π ∈ X.prefactors word sign n'},
    (Fin π.val.2.2.1 → Option (Fin m)) × (Fin π.val.2.2.2 → Option (Fin m))
  let ν (e : I) := largePrefactorShift hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let α' (e : I) := α - restrictSpacePrefix j.val j.isLt.le (ν e)
  let f (e : I) := largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let pref (e : I) (x : ComplexSpace (n + k)) :=
    flagShiftFrom (additiveChartExtension G) j.val (ν e) x * f e (complexOrdinaryPart x)
  let term (e : I) (p : ℤ) := paramExtract (additiveGeomPresentation hmodel X G)
    (additivePrefix_outerFringeKernel hmodel X G word sign n' e.1.val
      (largePrefactorUnit hmodel X G r₀ e.1.val
        (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)) Prod.fst p)
      (chartClock0Val G) j.val j.isLt.le (α' e)
  choose ρ₀ c₀ K₀ C₀ hρ₀ hc₀ hK₀ hC₀ Hs hHs hcoeff using fun e : I =>
    additivePrefix_primaryOuterExtract_bound hmodel X G word R O hO T hrooms
      r₀ hc sign j (α' e) hj hjmin n' e.1.val e.1.property
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
  choose ρ₁ c₁ K₁ C₁ hρ₁ hc₁ hK₁ hC₁ hpre using fun e : I =>
    shiftedOrdinary_exists_analytic_ball_bound hmodel X G j.val (ν e) (f e)
      (analyticOnNhd_largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2)
  obtain ⟨A, B, hA, hB, hbin⟩ :=
    binWindow_finite_product_logPlusNorm_bound N ρ₀ ρ₁ K₀ K₁ c₀ c₁ C₀ C₁
      hρ₀ hρ₁ hK₀ hK₁ hc₀ hc₁ hC₀ hC₁
  let H : RateThreshold m :=
    ⟨(Finset.univ : Finset I).toList.flatMap (fun e => (Hs e).comparisons)⟩
  let L : ComplexSpace (n + k) → ℂ := fun x => (16 : ℂ) * outerLeadLog hmodel G x
  have hLre (x) : (L x).re = 16 * (outerLeadLog hmodel G x).re := by
    simp [L, Complex.mul_re]
  have hfun : additivePrefixValue hmodel X G word sign j.val j.isLt.le α =
      fun x => ∑ᶠ p : ℤ, (binBump ((L x).re - p) : ℂ) *
        ∑ e : I, pref e x * term e p x := by
    funext x
    simp only [additivePrefixValue, hc, if_pos hjmin, hLre]
    apply finsum_congr
    intro p
    congr 1
    symm
    dsimp only [I, pref, term, ν, α', f, n', additivePrefix_outerFringeKernel]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    symm
    exact Finset.sum_subtype (X.prefactors word sign (additiveCharge hmodel G α))
      (fun _ => Iff.rfl) _
  refine ⟨A, B, hA, hB, H, ?_, ?_⟩
  · intro e he
    obtain ⟨idx, _, hidx⟩ := List.mem_flatMap.mp he
    exact hHs idx e hidx
  intro i z hz hr hx t ht hscales hre w hw
  rw [hfun]
  apply hbin (n + k) L pref term ((T.test i).input z) t ht ?_ w hw
  intro e
  have hready : (Hs e).Ready (T.test i).path z.re := by
    intro q hq
    exact hr q (List.mem_flatMap.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), hq⟩)
  have hF := hcoeff e i z hz hready hx t ht hscales hre
  have hP := hpre e ((T.test i).input z)
    (additivePrefix_plan_input_ordinaryBall hmodel X G word R O hO (T.test i) sign j z hz)
    t ht (fun l hl => hscales l (Fin.le_def.mpr hl))
      (fun l hl => hre l (Fin.le_def.mpr hl))
  let x₀ := (T.test i).input z
  let p₀ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋
  have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
    simp only [Finset.mem_Icc]; omega
  have hF₀ := hF p₀ hp₀
  refine ⟨?_, ?_, hP.1, hP.2, ?_⟩
  · intro x hxball
    exact analyticAt_const.mul (hF₀.1 x hxball)
  · intro x hxball
    calc
      ‖L x - L x₀‖ = 16 * ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ := by
        dsimp [L]
        rw [← mul_sub, norm_mul]
        norm_num
      _ ≤ 16 * (1 / 64) :=
        mul_le_mul_of_nonneg_left (hF₀.2.1 x hxball) (by norm_num)
      _ ≤ 1 := by norm_num
  · intro p hp
    have hp' : p ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
      simpa only [hLre] using hp
    have hFp := hF p hp'
    exact ⟨hFp.2.2.1, hFp.2.2.2⟩

/-- With both leading clock nodes retired, the primary-clock prefactors share a rectangular
two-bin estimate. The formal outer cutoff cap bounds the frozen rectangular polynomials.
Finite reciprocal-radius sums give a common analytic ball for every prefactor and both clocks.
Source: `06-additive.tex:1279–1384,1436–1450,1534–1550`;
`07-regular.tex:459–509,528–557`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_doubleWeightedScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (r₀ : Fin G.primaryCount) (hc : G.clockExpression 0 = .primary r₀)
    (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (hjl : (primaryLead (G.primary r₀)).val < j)
    (hjsQ : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)))
    (hcap : ∀ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
      (X.formal_bound word sign (additiveCharge hmodel G α) π).choose *
        propOuter X G word sign (additiveCharge hmodel G α) ≤ 1 / 8) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ x₀ ∈ additivePrefixDomain hmodel X G sign j,
        complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (additiveOrdRadius X G) →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l.val →
          ‖flagScales (additiveChartExtension G) x₀ l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l.val →
          |(flagScales (additiveChartExtension G) x₀ l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j hj α) x₀) ≤ A + B * t := by
  classical
  let n' := additiveCharge hmodel G α
  let P := additiveGeomPresentation hmodel X G
  let I := Σ π : {π // π ∈ X.prefactors word sign n'},
    (Fin π.val.2.2.1 → Option (Fin m)) × (Fin π.val.2.2.2 → Option (Fin m))
  let ν (e : I) := largePrefactorShift hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let α' (e : I) := α - restrictSpacePrefix j hj (ν e)
  let f (e : I) := largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2
  let pref (e : I) (x : ComplexSpace (n + k)) :=
    flagShiftFrom (additiveChartExtension G) j (ν e) x * f e (complexOrdinaryPart x)
  let term (e : I) (p q : ℤ) := paramExtract P
    (additivePrefix_doubleFormalKernel hmodel X G word sign n' e.1.val r₀
      (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2) p q)
    (fun _ => 0) j hj (α' e)
  let LQ : ComplexSpace (n + k) → ℂ := fun x => (16 : ℂ) * outerLeadLog hmodel G x
  let Lq : ComplexSpace (n + k) → ℂ := fun x => (16 : ℂ) * innerLeadLog G r₀ x
  have hLQre (x) : (LQ x).re = 16 * (outerLeadLog hmodel G x).re := by
    simp [LQ, Complex.mul_re]
  have hLqre (x) : (Lq x).re = 16 * (innerLeadLog G r₀ x).re := by
    simp [Lq, Complex.mul_re]
  have hfun : additivePrefixValue hmodel X G word sign j hj α =
      fun x => ∑ᶠ p : ℤ, (binBump ((LQ x).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump ((Lq x).re - q) : ℂ) *
          ∑ e : I, pref e x * term e p q x := by
    funext x
    have hfirst : ¬ j ≤ min (primaryLead (G.primary r₀)).val
        (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
          F.coefficient (primaryLead (G.primary r₀)))) := by omega
    have hdouble : (primaryLead (G.primary r₀)).val < j ∧
        j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := ⟨hjl, hjsQ⟩
    simp only [additivePrefixValue, hc, if_neg hfirst, if_pos hdouble, hLQre, hLqre]
    apply finsum_congr
    intro p
    congr 1
    apply finsum_congr
    intro q
    congr 1
    symm
    dsimp only [I, pref, term, ν, α', f, P, n', additivePrefix_doubleFormalKernel]
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_prod_type]
    symm
    exact Finset.sum_subtype (X.prefactors word sign (additiveCharge hmodel G α))
      (fun _ => Iff.rfl) _
  by_cases hI : Nonempty I
  · let e₀ : I := Classical.choice hI
    have hjsq : j ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀))) :=
      hjsQ.trans (inner_retirement_order_local hmodel G hc).2.2.1
    choose ρ₀ c₀ K₀ C₀ hρ₀ hc₀ hK₀ hC₀ hcoeff using fun e : I =>
      additivePrefix_doubleFormalExtract_bound hmodel X G word r₀ hc sign j hj (α' e)
        hjsQ hjsq n' e.1.val e.1.property (hcap e.1.val e.1.property)
        (logChoiceUnitCount e.2.1) (logChoiceUnitCount e.2.2)
    choose ρ₁ c₁ K₁ C₁ hρ₁ hc₁ hK₁ hC₁ hpre using fun e : I =>
      shiftedOrdinary_exists_analytic_ball_bound hmodel X G j (ν e) (f e)
        (analyticOnNhd_largePrefactorOrd hmodel X G r₀ n' e.1.val e.2.1 e.2.2)
    let Sρ := ∑ e : I, (1 / ρ₀ e + 1 / ρ₁ e)
    have hSρ : 0 ≤ Sρ := Finset.sum_nonneg fun e _ =>
      add_nonneg (one_div_pos.mpr (hρ₀ e)).le (one_div_pos.mpr (hρ₁ e)).le
    let ρ : ℝ := 1 / (1 + Sρ)
    have hden : 0 < 1 + Sρ := by linarith
    have hρ : 0 < ρ := one_div_pos.mpr hden
    have hρle (e : I) : ρ ≤ ρ₀ e ∧ ρ ≤ ρ₁ e := by
      have hs : 1 / ρ₀ e + 1 / ρ₁ e ≤ Sρ := Finset.single_le_sum
        (fun e _ => add_nonneg (one_div_pos.mpr (hρ₀ e)).le
          (one_div_pos.mpr (hρ₁ e)).le) (Finset.mem_univ e)
      have h₀ : 1 / ρ₀ e ≤ 1 + Sρ := by linarith [(one_div_pos.mpr (hρ₁ e)).le]
      have h₁ : 1 / ρ₁ e ≤ 1 + Sρ := by linarith [(one_div_pos.mpr (hρ₀ e)).le]
      constructor
      · apply (div_le_iff₀ hden).mpr
        calc
          1 = ρ₀ e * (1 / ρ₀ e) := by field_simp [(hρ₀ e).ne']
          _ ≤ ρ₀ e * (1 + Sρ) := mul_le_mul_of_nonneg_left h₀ (hρ₀ e).le
      · apply (div_le_iff₀ hden).mpr
        calc
          1 = ρ₁ e * (1 / ρ₁ e) := by field_simp [(hρ₁ e).ne']
          _ ≤ ρ₁ e * (1 + Sρ) := mul_le_mul_of_nonneg_left h₁ (hρ₁ e).le
    let c := ∑ e : I, (c₀ e + c₁ e)
    let C := ∑ e : I, (C₀ e + C₁ e)
    have hc' : 0 ≤ c := Finset.sum_nonneg fun e _ => add_nonneg (hc₀ e) (hc₁ e)
    have hC : 0 ≤ C := Finset.sum_nonneg fun e _ => add_nonneg (hC₀ e) (hC₁ e)
    have hcle (e : I) : c₀ e ≤ c ∧ c₁ e ≤ c := by
      have h : c₀ e + c₁ e ≤ c := Finset.single_le_sum
        (fun e _ => add_nonneg (hc₀ e) (hc₁ e)) (Finset.mem_univ e)
      constructor <;> linarith [hc₀ e, hc₁ e]
    have hCle (e : I) : C₀ e + C₁ e ≤ C := Finset.single_le_sum
      (fun e _ => add_nonneg (hC₀ e) (hC₁ e)) (Finset.mem_univ e)
    let M := max 1 (∑ e : I, K₁ e * K₀ e)
    have hM : 1 ≤ M := le_max_left _ _
    obtain ⟨A, B, hA, hB, hbin⟩ :=
      doubleBinWindow_logPlusNorm_bound_of_analytic_balls N ρ M c C hρ hM hc' hC
    refine ⟨A, B, hA, hB, ?_⟩
    intro x₀ hx hord t ht hscales hre w hw
    have hxP := additivePrefixDomain_subset_extractDomain hmodel X G sign j hx
    have hsub₀ (e : I) : Metric.ball x₀ (ρ * Real.exp (-(c * t))) ⊆
        Metric.ball x₀ (ρ₀ e * Real.exp (-(c₀ e * t))) := by
      apply Metric.ball_subset_ball
      exact mul_le_mul (hρle e).1
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hcle e).1 ht)))
        (Real.exp_nonneg _) (hρ₀ e).le
    have hsub₁ (e : I) : Metric.ball x₀ (ρ * Real.exp (-(c * t))) ⊆
        Metric.ball x₀ (ρ₁ e * Real.exp (-(c₁ e * t))) := by
      apply Metric.ball_subset_ball
      exact mul_le_mul (hρle e).2
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (hcle e).2 ht)))
        (Real.exp_nonneg _) (hρ₁ e).le
    let p₀ : ℤ := ⌊16 * (outerLeadLog hmodel G x₀).re⌋
    let q₀ : ℤ := ⌊16 * (innerLeadLog G r₀ x₀).re⌋
    have hp₀ : p₀ ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by
      simp only [Finset.mem_Icc]; omega
    have hq₀ : q₀ ∈ Finset.Icc (q₀ - 1) (q₀ + 2) := by
      simp only [Finset.mem_Icc]; omega
    have hF₀ := hcoeff e₀ x₀ hxP hord t ht hscales hre p₀ hp₀ q₀ hq₀
    rw [hfun]
    apply hbin (n + k) LQ Lq (fun p q x => ∑ e : I, pref e x * term e p q x)
      x₀ t ht ?_ ?_ ?_ ?_ ?_ w hw
    · intro x hxball
      exact analyticAt_const.mul (hF₀.1 x (hsub₀ e₀ hxball))
    · intro x hxball
      exact analyticAt_const.mul (hF₀.2.1 x (hsub₀ e₀ hxball))
    · intro x hxball
      calc
        ‖LQ x - LQ x₀‖ = 16 * ‖outerLeadLog hmodel G x - outerLeadLog hmodel G x₀‖ := by
          dsimp [LQ]; rw [← mul_sub, norm_mul]; norm_num
        _ ≤ 16 * (1 / 64) := mul_le_mul_of_nonneg_left
          (hF₀.2.2.1 x (hsub₀ e₀ hxball)) (by norm_num)
        _ ≤ 1 := by norm_num
    · intro x hxball
      calc
        ‖Lq x - Lq x₀‖ = 16 * ‖innerLeadLog G r₀ x - innerLeadLog G r₀ x₀‖ := by
          dsimp [Lq]; rw [← mul_sub, norm_mul]; norm_num
        _ ≤ 16 * (1 / 64) := mul_le_mul_of_nonneg_left
          (hF₀.2.2.2.1 x (hsub₀ e₀ hxball)) (by norm_num)
        _ ≤ 1 := by norm_num
    · intro p hp q hq
      have hp' : p ∈ Finset.Icc (p₀ - 1) (p₀ + 2) := by simpa only [hLQre] using hp
      have hq' : q ∈ Finset.Icc (q₀ - 1) (q₀ + 2) := by simpa only [hLqre] using hq
      have hF (e : I) := hcoeff e x₀ hxP hord t ht hscales hre p hp' q hq'
      have hP (e : I) := hpre e x₀ hord t ht hscales hre
      refine ⟨?_, ?_⟩
      · intro x hxball
        exact Finset.analyticAt_fun_sum _ fun e _ =>
          ((hP e).1 x (hsub₁ e hxball)).mul ((hF e).2.2.2.2.1 x (hsub₀ e hxball))
      intro x hxball
      calc
        ‖∑ e : I, pref e x * term e p q x‖ ≤ ∑ e : I, ‖pref e x * term e p q x‖ :=
          norm_sum_le _ _
        _ ≤ ∑ e : I, (K₁ e * K₀ e) * Real.exp (C * t) := by
          apply Finset.sum_le_sum
          intro e _
          have hK₁e : 0 ≤ K₁ e := zero_le_one.trans (hK₁ e)
          have hK₀e : 0 ≤ K₀ e := zero_le_one.trans (hK₀ e)
          calc
            ‖pref e x * term e p q x‖ = ‖pref e x‖ * ‖term e p q x‖ := norm_mul _ _
            _ ≤ (K₁ e * Real.exp (C₁ e * t)) * (K₀ e * Real.exp (C₀ e * t)) :=
              mul_le_mul ((hP e).2 x (hsub₁ e hxball))
                ((hF e).2.2.2.2.2 x (hsub₀ e hxball)) (norm_nonneg _)
                (mul_nonneg hK₁e (Real.exp_nonneg _))
            _ = (K₁ e * K₀ e) * Real.exp ((C₀ e + C₁ e) * t) := by
              rw [show (C₀ e + C₁ e) * t = C₀ e * t + C₁ e * t by ring, Real.exp_add]
              ring
            _ ≤ (K₁ e * K₀ e) * Real.exp (C * t) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hCle e) ht))
                (mul_nonneg hK₁e hK₀e)
        _ = (∑ e : I, K₁ e * K₀ e) * Real.exp (C * t) :=
          (Finset.sum_mul Finset.univ (fun e : I => K₁ e * K₀ e) (Real.exp (C * t))).symm
        _ ≤ M * Real.exp (C * t) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
  · haveI : IsEmpty I := ⟨fun e => hI ⟨e⟩⟩
    refine ⟨0, 0, le_rfl, le_rfl, ?_⟩
    intro x₀ hx hord t ht hscales hre w hw
    rw [hfun]
    have hzero : (fun x => ∑ᶠ p : ℤ, (binBump ((LQ x).re - p) : ℂ) *
        ∑ᶠ q : ℤ, (binBump ((Lq x).re - q) : ℂ) *
          ∑ e : I, pref e x * term e p q x) = fun _ => 0 := by
      funext x
      simp
    rw [hzero, complexIndependentJet_const_zero_local]
    simp [logPlusNorm]

/-- Full-room estimates for the bin-weighted prefix values. Freeze the active
anchor orders on the four local outer and inner bins. On each such bin the
optimal Gevrey sums are uniformly bounded by `norm_optimalGevreySum_le`;
Cauchy estimates apply to the frozen analytic coefficient terms. Control the
smooth weights with `binWindow_independentJet_bound`, once for each clock.
Choose a threshold making the inner angular and anchor margins uniform on
these rooms, using the chart room phases, retained gaps and geometric error.
The explicit shifts have the bound `additivePrefix_shiftScaleBound`.
Source: `06-additive.tex:1209–1300,1436–1550`;
`07-regular.tex:459–477,528–557`; `04-calculus.tex:280–313`. -/
theorem additivePrefix_weightedScaleBound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (R O : PacketRequest m n k b)
    (hO : (additivePrefixPlan hmodel X G word (additivePrefixData_mk hmodel X G word) R).working.Refines O)
    {ι : Type} (T : ControlledPacketTests F b O ι)
    (hrooms : ∀ i, ChartTestRooms (additiveChartExtension G) (T.test i))
    (sign : Bool) (j : Fin m) (α : Space j.val)
    (hlead : (additiveOuterLeadNode hmodel G).val < j.val)
    (hweighted : additiveWeightedBand hmodel G j.val) (N : ℕ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i (z : ℂ), z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re →
        (T.test i).input z ∈ additivePrefixDomain hmodel X G sign j.val →
        ∀ t : ℝ, 0 ≤ t →
        (∀ l : Fin m, j ≤ l →
          ‖flagScales (additiveChartExtension G) ((T.test i).input z) l‖ ≤ Real.exp t) →
        (∀ l : Fin m, j ≤ l →
          |(flagScales (additiveChartExtension G) ((T.test i).input z) l).re| ≤ t) →
        ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ N →
          logPlusNorm (complexIndependentJet w
            (additivePrefixValue hmodel X G word sign j.val j.isLt.le α)
            ((T.test i).input z)) ≤ A + B * t := by
  classical
  cases hc : G.clockExpression 0 with
  | ordinary v₀ =>
      have hjs : j.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) := by
        simpa only [additiveWeightedBand, hc] using hweighted
      obtain ⟨A, B, hA, hB, hbound⟩ := additivePrefix_ordinaryWeightedScaleBound
        hmodel X G word hc sign j.val j.isLt.le α hjs N
      refine ⟨A, B, hA, hB, ⟨[]⟩, ?_, ?_⟩
      · intro e he
        simp at he
      intro i z hz _ hx t ht hscales hre w hw
      exact hbound ((T.test i).input z) hx
        (additivePrefix_plan_input_ordinaryBall hmodel X G word R O hO (T.test i) sign j z hz)
        t ht (fun l hl => hscales l (Fin.le_def.mpr hl))
          (fun l hl => hre l (Fin.le_def.mpr hl)) w hw
  | primary r₀ =>
      by_cases hjmin : j.val ≤ min (primaryLead (G.primary r₀)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r₀))))
      · exact additivePrefix_primaryOuterWeightedScaleBound hmodel X G word R O hO T hrooms
          r₀ hc sign j α (by omega) hjmin N
      · have hcases : j.val ≤ min (primaryLead (G.primary r₀)).val
            (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
              F.coefficient (primaryLead (G.primary r₀)))) ∨
            ((primaryLead (G.primary r₀)).val < j.val ∧
              j.val ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))) ∨
            ((primaryLead (G.primary r₀)).val < j.val ∧
              flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G)) < j.val ∧
              j.val ≤ flagFirstIndex (F.coefficient (primaryLead (G.primary r₀)))) := by
          simpa only [additiveWeightedBand, hc] using hweighted
        rcases hcases with hfirst | hdouble | ⟨hjl, hret, hjs⟩
        · exact (hjmin hfirst).elim
        · have hcap : ∀ π ∈ X.prefactors word sign (additiveCharge hmodel G α),
              (X.formal_bound word sign (additiveCharge hmodel G α) π).choose *
                propOuter X G word sign (additiveCharge hmodel G α) ≤ 1 / 8 := by
            intro π hπ
            let G₀ := (X.formal_bound word sign (additiveCharge hmodel G α) π).choose
            have hG₀pos : 0 < G₀ :=
              (X.formal_bound word sign (additiveCharge hmodel G α) π).choose_spec.1
            have hprop_le : propOuter X G word sign (additiveCharge hmodel G α) ≤
                1 / (8 * max 1 G₀) := by
              unfold propOuter
              dsimp only
              refine (min_le_right _ _).trans ?_
              have hmem : 1 / (8 * max 1 G₀) ∈
                  (X.prefactors word sign (additiveCharge hmodel G α)).image
                    (fun π => 1 / (8 * max 1
                      (X.formal_bound word sign (additiveCharge hmodel G α) π).choose)) :=
                Finset.mem_image_of_mem _ hπ
              exact (Finset.fold_min_le _).mpr (Or.inr ⟨_, hmem, le_refl _⟩)
            have hMpos : 0 < max 1 G₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
            have hM : G₀ ≤ max 1 G₀ := le_max_right _ _
            calc
              G₀ * propOuter X G word sign (additiveCharge hmodel G α) ≤
                  G₀ * (1 / (8 * max 1 G₀)) :=
                mul_le_mul_of_nonneg_left hprop_le hG₀pos.le
              _ ≤ 1 / 8 := by
                rw [mul_one_div, div_le_iff₀ (mul_pos (by norm_num) hMpos)]
                linarith
          obtain ⟨A, B, hA, hB, hbound⟩ := additivePrefix_doubleWeightedScaleBound
            hmodel X G word r₀ hc sign j.val j.isLt.le α hdouble.1 hdouble.2 hcap N
          refine ⟨A, B, hA, hB, ⟨[]⟩, ?_, ?_⟩
          · intro e he
            simp at he
          intro i z hz _ hx t ht hscales hre w hw
          exact hbound ((T.test i).input z) hx
            (additivePrefix_plan_input_ordinaryBall hmodel X G word R O hO (T.test i) sign j z hz)
            t ht (fun l hl => hscales l (Fin.le_def.mpr hl))
              (fun l hl => hre l (Fin.le_def.mpr hl)) w hw
        · obtain ⟨A, B, hA, hB, hbound⟩ := additivePrefix_innerWeightedScaleBound
            hmodel X G word r₀ hc sign j.val j.isLt.le α hjl hret hjs N
          refine ⟨A, B, hA, hB, ⟨[]⟩, ?_, ?_⟩
          · intro e he
            simp at he
          intro i z hz _ hx t ht hscales hre w hw
          exact hbound ((T.test i).input z) hx
            (additivePrefix_plan_input_ordinaryBall hmodel X G word R O hO (T.test i) sign j z hz)
            t ht (fun l hl => hscales l (Fin.le_def.mpr hl))
              (fun l hl => hre l (Fin.le_def.mpr hl)) w hw

end Hilbert16.AdditiveA
