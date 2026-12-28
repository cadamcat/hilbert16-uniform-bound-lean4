import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableRecipe
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.BinTransition.SmallRetirementDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotShiftZero
import Hilbert16.MixedLayers.Weighted.Pending.SmallValueAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.MixedLayers.Weighted.SmallSlotDefs
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The retirement head and tail are holomorphic on the stage-true rooms
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem smallRetire_analyticAt_eval_fst {d : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (t : Fin d)
    (x : (Fin d → ℂ) × X) : AnalyticAt ℂ (fun q => q.1 t) x := by
  let ev : (Fin d → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) t
  have hev : AnalyticAt ℂ ev (x.1) := ev.analyticAt _
  have hfst : AnalyticAt ℂ (fun q : (Fin d → ℂ) × X => q.1) x := analyticAt_fst
  have hcomp := hev.comp hfst
  change AnalyticAt ℂ (fun q : (Fin d → ℂ) × X => q.1 t) x at hcomp
  exact hcomp

private theorem smallRetire_ratioUnit_analyticOnNhd {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E) :
    AnalyticOnNhd ℂ (g.ratioUnit E) Y.ordinaryDomain := by
  have hE : Y.ordinaryDomain ⊆ E.domain := by
    intro w hw
    have hw' : w ∈ E.domain ∩ (Y.clock 0).domain ∩ (Y.clock 1).domain ∩
        ⋂ j, (Y.bounded j).domain := by simpa [MixedChartData.ordinaryDomain] using hw
    rcases hw' with ⟨⟨⟨hE, _⟩, _⟩, _⟩
    exact hE
  have h0 := (E.background_analytic (g.leadingNode 0)).mono hE
  have h1 := (E.background_analytic (g.leadingNode (otherMixedClock 0))).mono hE
  have hr := (E.background_analytic g.ratioNode).mono hE
  have hexp : AnalyticOnNhd ℂ (fun w => Complex.exp
      (E.background w (g.leadingNode 0) - E.background w (g.leadingNode (otherMixedClock 0)) -
        E.background w g.ratioNode)) Y.ordinaryDomain := by
    exact (h0.sub h1 |>.sub hr).cexp
  have hconst : AnalyticOnNhd ℂ
      (fun _ : ComplexSpace n => ((g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ))
      Y.ordinaryDomain := analyticOnNhd_const
  change AnalyticOnNhd ℂ (fun w : ComplexSpace n =>
    ((g.leadingCoeff 0 / g.leadingCoeff (otherMixedClock 0) : ℝ) : ℂ) *
      Complex.exp (E.background w (g.leadingNode 0) -
        E.background w (g.leadingNode (otherMixedClock 0)) - E.background w g.ratioNode))
    Y.ordinaryDomain
  exact hconst.mul hexp

private theorem smallRetire_inverseRatio_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y.2 ∈ Y.ordinaryDomain)
    (hden : g.ratioUnit E y.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0) :
    AnalyticAt ℂ (fun z => smallInverseRatio g E z) y := by
  have hunit : AnalyticAt ℂ (fun z => g.ratioUnit E z.2) y := by
    exact ((smallRetire_ratioUnit_analyticOnNhd g Y) y.2 hy).comp
      (analyticAt_snd)
  have hnum : AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) y := by
    have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
        AnalyticAt ℂ (fun z => (fastPoleRatio g E).numerator t z.2 * z.1 t) y := by
      have hcoeff : AnalyticAt ℂ (fun z => (fastPoleRatio g E).numerator t z.2) y := by
        change AnalyticAt ℂ
          (fun z => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1) y
        exact analyticAt_const
      exact hcoeff.mul (smallRetire_analyticAt_eval_fst t y)
    have hsum : AnalyticAt ℂ (fun z => ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) y :=
      Finset.analyticAt_fun_sum _ fun t _ => hterm t
    exact analyticAt_const.add hsum
  have hden' : AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) y := by
    have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
        AnalyticAt ℂ (fun z => (fastPoleRatio g E).denominator t z.2 * z.1 t) y := by
      have hcoeff : AnalyticAt ℂ (fun z => (fastPoleRatio g E).denominator t z.2) y := by
        change AnalyticAt ℂ
          (fun z => fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1) y
        exact analyticAt_const
      exact hcoeff.mul (smallRetire_analyticAt_eval_fst t y)
    have hsum : AnalyticAt ℂ (fun z => ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) y :=
      Finset.analyticAt_fun_sum _ fun t _ => hterm t
    exact analyticAt_const.add hsum
  have hinv : AnalyticAt ℂ
      (fun z => z.1 (fastPoleRatio g E).inverseSlot) y := by
    exact smallRetire_analyticAt_eval_fst (fastPoleRatio g E).inverseSlot y
  have hnumDen : AnalyticAt ℂ
      (fun z => z.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) y := hinv.mul hden'
  have hdivDen : AnalyticAt ℂ
      (fun z => g.ratioUnit E z.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) y := hunit.mul hnum
  have hratio := hnumDen.div hdivDen hden
  have hratioPoint : AnalyticAt ℂ (fun z :
      (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      (z.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) /
        (g.ratioUnit E z.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t))) y := by
    have heq : (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        (z.1 (fastPoleRatio g E).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) /
          (g.ratioUnit E z.2 *
            (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t))) =
        (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
          z.1 (fastPoleRatio g E).inverseSlot *
          (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) /
          (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
            g.ratioUnit E z.2 *
            (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) := by
      funext z
      rfl
    exact heq ▸ hratio
  have heq : (fun z => smallInverseRatio g E z) = fun z =>
      (z.1 (fastPoleRatio g E).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t)) /
        (g.ratioUnit E z.2 *
          (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) := by
    funext z
    simp [smallInverseRatio, smallTheta, fastPoleRatio]
  exact heq ▸ hratioPoint

private theorem smallRetire_chargeSet_nonneg {G : MixedTreeCoefficients S}
    (I : MixedSmallInputs G) {ν : ℝ} (hν : ν ∈ smallChargeSet S) : 0 ≤ ν := by
  by_cases hzero : ν = 0
  · simp [hzero]
  · have htree : ν ∈ mixedTreeChargeSet S 0 := by
      simpa [smallChargeSet, hzero] using hν
    rcases htree with ⟨T, hT⟩
    rcases Finset.mem_image.mp hT with ⟨j, -, hEq⟩
    have hmain := I.costs.main_nonnegative T j
    rw [hEq] at hmain
    exact hmain

private theorem smallRetire_baseSlotAt_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (s : FastSlot m) (hs : s.Valid g)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S} :
    AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 s hs) q := by
  let proj₁ :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S →L[ℂ]
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
    ContinuousLinearMap.fst ℂ _ _
  let proj₂ :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) →L[ℂ]
        (Fin (Fintype.card (FastSlotIndex g)) → ℂ) :=
    ContinuousLinearMap.fst ℂ _ _
  let proj := proj₂.comp proj₁
  let ev : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ)
      (fastSlotEquiv g ⟨s, hs⟩)
  have hcomp := (ev.comp proj).analyticAt q
  change AnalyticAt ℂ (fun z => z.1.1 (fastSlotEquiv g ⟨s, hs⟩)) q at hcomp
  exact hcomp

private theorem smallRetire_analyticAt_baseCoord {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (t : Fin (Fintype.card (FastSlotIndex g)))
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S} :
    AnalyticAt ℂ (fun z => z.1.1 t) q := by
  let proj₁ :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S →L[ℂ]
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
    ContinuousLinearMap.fst ℂ _ _
  let proj₂ :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) →L[ℂ]
        (Fin (Fintype.card (FastSlotIndex g)) → ℂ) :=
    ContinuousLinearMap.fst ℂ _ _
  let proj := proj₂.comp proj₁
  let ev : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : Fin (Fintype.card (FastSlotIndex g)) => ℂ) t
  have hcomp := (ev.comp proj).analyticAt q
  change AnalyticAt ℂ (fun z => z.1.1 t) q at hcomp
  exact hcomp

private theorem smallRetire_analyticAt_baseOrdinary {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S} : AnalyticAt ℂ (fun z => z.1.2) q := by
  have hfst : AnalyticAt ℂ (fun z => z.1) q := analyticAt_fst
  have hsnd : AnalyticAt ℂ (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) ×
      ComplexSpace n => z.2) q.1 := analyticAt_snd
  have h := hsnd.comp hfst
  change AnalyticAt ℂ (fun z => z.1.2) q at h
  exact h

private theorem smallRetire_numeratorCorrection_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :
    AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) q := by
  have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun z => (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) q := by
    change AnalyticAt ℂ
      (fun z => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1 * z.1.1 t) q
    exact analyticAt_const.mul (smallRetire_analyticAt_baseCoord g t)
  have hsum : AnalyticAt ℂ
      (fun z => ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) q :=
    Finset.analyticAt_fun_sum _ fun t _ => hterm t
  exact analyticAt_const.add hsum

private theorem smallRetire_denominatorCorrection_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) {E : FlagChartExtension D}
    (q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S) :
    AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t) q := by
  have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
      AnalyticAt ℂ (fun z => (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t) q := by
    change AnalyticAt ℂ
      (fun z => fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1 * z.1.1 t) q
    exact analyticAt_const.mul (smallRetire_analyticAt_baseCoord g t)
  have hsum : AnalyticAt ℂ
      (fun z => ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t) q :=
    Finset.analyticAt_fun_sum _ fun t _ => hterm t
  exact analyticAt_const.add hsum

private theorem smallRetire_slotPolydisc_isOpen {d : ℕ} {R : ℝ} :
    IsOpen {z : Fin d → ℂ | ∀ i, ‖z i‖ < R} := by
  have heq : {z : Fin d → ℂ | ∀ i, ‖z i‖ < R} = ⋂ i, {z : Fin d → ℂ | ‖z i‖ < R} := by
    ext z
    simp
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (continuous_norm.comp (continuous_apply i))

private theorem smallRetire_jointTrue_isOpen {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (Y : MixedChartData A E)
    (ε r ν : ℝ) (p : ℤ) :
    IsOpen (smallJointWideRoom G g Y ε r ν true p) := by
  apply Metric.isOpen_iff.mpr
  intro q hq
  rcases hq with ⟨hordinary, hcoeff, hslots, hnum, hden, -, hfloor⟩
  have hOrdAt : AnalyticAt ℂ (fun z => z.1.2) q := smallRetire_analyticAt_baseOrdinary g
  have hCoeffAt : AnalyticAt ℂ (fun z => z.2) q := analyticAt_snd
  have hSlotVecAt : AnalyticAt ℂ (fun z => z.1.1) q := by
    let p₁ : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S) →L[ℂ]
        ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) :=
      ContinuousLinearMap.fst ℂ _ _
    let p₂ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) →L[ℂ]
        (Fin (Fintype.card (FastSlotIndex g)) → ℂ) := ContinuousLinearMap.fst ℂ _ _
    change AnalyticAt ℂ (fun z => z.1.1) q
    exact (p₂.comp p₁).analyticAt q
  have hNumAt := smallRetire_numeratorCorrection_analyticAt (E := E) g q
  have hDenAt := smallRetire_denominatorCorrection_analyticAt (E := E) g q
  have hunitY := (smallRetire_ratioUnit_analyticOnNhd g Y) q.1.2 hordinary
  have hunitAtY : AnalyticAt ℂ (fun y => g.ratioUnit E y.2) q.1 :=
    hunitY.comp analyticAt_snd
  have hunitAt : AnalyticAt ℂ (fun z => g.ratioUnit E z.1.2) q :=
    hunitAtY.comp analyticAt_fst
  have hnumAt : AnalyticAt ℂ
      (fun z => g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t)) q :=
    hunitAt.mul hNumAt
  have hOrdEvent : ∀ᶠ z in nhds q, z.1.2 ∈ Y.ordinaryDomain :=
    hOrdAt.continuousAt.preimage_mem_nhds
      ((isOpen_mixedChartData_ordinaryDomain Y).mem_nhds hordinary)
  have hCoeffEvent : ∀ᶠ z in nhds q,
      z.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) :=
    hCoeffAt.continuousAt.preimage_mem_nhds
      (I.normal.room_open.mem_nhds hcoeff)
  have hSlotEvent : ∀ᶠ z in nhds q, ∀ t, ‖z.1.1 t‖ < 2 * r :=
    hSlotVecAt.continuousAt.preimage_mem_nhds (smallRetire_slotPolydisc_isOpen.mem_nhds hslots)
  have hNumEvent : ∀ᶠ z in nhds q,
      g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 :=
    hnumAt.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hnum)
  have hDenEvent : ∀ᶠ z in nhds q,
      1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t ≠ 0 :=
    hDenAt.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hden)
  have hunitNormAt : ContinuousAt (fun z => ‖g.ratioUnit E z.1.2‖) q :=
    hunitAt.continuousAt.norm
  have hFloorEvent : ∀ᶠ z in nhds q, 2048 * ε < ‖g.ratioUnit E z.1.2‖ :=
    hunitNormAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hfloor)
  let Good : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S) → Prop := fun z =>
    z.1.2 ∈ Y.ordinaryDomain ∧
      z.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
      (∀ t, ‖z.1.1 t‖ < 2 * r) ∧
      g.ratioUnit E z.1.2 *
        (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
      1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t ≠ 0 ∧
      2048 * ε < ‖g.ratioUnit E z.1.2‖
  have hGoodEvent : ∀ᶠ z in nhds q, Good z := by
    filter_upwards [hOrdEvent, hCoeffEvent, hSlotEvent, hNumEvent, hDenEvent, hFloorEvent]
      with z hO hC hS hN hD hF
    exact ⟨hO, hC, hS, hN, hD, hF⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hGoodEvent
  refine ⟨ρ, hρ, ?_⟩
  intro z hz
  rcases hball hz with ⟨hO, hC, hS, hN, hD, hF⟩
  change z.1.2 ∈ Y.ordinaryDomain ∧
    z.2 ∈ mixedSmallCoefficientRoom G (64 * mixedContourBase (mixedRoomData S)) ∧
    (∀ t, ‖z.1.1 t‖ < 2 * r) ∧
    g.ratioUnit E z.1.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t z.1.2 * z.1.1 t) ≠ 0 ∧
    1 + ∑ t, (fastPoleRatio g E).denominator t z.1.2 * z.1.1 t ≠ 0 ∧
    (true = false → _) ∧ 2048 * ε < ‖g.ratioUnit E z.1.2‖
  refine ⟨hO, hC, hS, hN, hD, ?_, hF⟩
  intro hfalse
  cases hfalse

private theorem smallRetire_smallSlotShift_zero {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (ν : ℝ)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) :
    smallSlotShift g ν 0 z = z := by
  funext t
  cases h : ((fastSlotEquiv g).symm t).1 <;>
    simp [smallSlotShift, h, fastClockShift, fastSlotShift_zero]

/-- The unit factor `(1 + ∑ denominators) / (ratio unit · (1 + ∑ numerators))` of the inverse ratio is analytic at
a point of the ordinary domain where the unit denominator is nonzero. Source: `08-mixed.tex:120–126,1166–1175`. -/
private theorem smallRetire_inverseUnit_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y.2 ∈ Y.ordinaryDomain)
    (hden : g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 * y.1 t) ≠ 0) :
    AnalyticAt ℂ (fun z => smallInverseUnitAt g E z) y := by
  have hunit : AnalyticAt ℂ (fun z => g.ratioUnit E z.2) y :=
    ((smallRetire_ratioUnit_analyticOnNhd g Y) y.2 hy).comp analyticAt_snd
  have hnum : AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) y := by
    have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
        AnalyticAt ℂ (fun z => (fastPoleRatio g E).numerator t z.2 * z.1 t) y := by
      have hcoeff : AnalyticAt ℂ (fun z => (fastPoleRatio g E).numerator t z.2) y := by
        change AnalyticAt ℂ (fun z => fastThetaCoeff g 0 ((fastSlotEquiv g).symm t).1) y
        exact analyticAt_const
      exact hcoeff.mul (smallRetire_analyticAt_eval_fst t y)
    have hsum : AnalyticAt ℂ (fun z => ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t) y :=
      Finset.analyticAt_fun_sum _ fun t _ => hterm t
    exact analyticAt_const.add hsum
  have hdivDen : AnalyticAt ℂ
      (fun z => g.ratioUnit E z.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) y :=
    hunit.mul hnum
  have hdenAt : AnalyticAt ℂ
      (fun z => 1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) y := by
    have hterm (t : Fin (Fintype.card (FastSlotIndex g))) :
        AnalyticAt ℂ (fun z => (fastPoleRatio g E).denominator t z.2 * z.1 t) y := by
      have hcoeff : AnalyticAt ℂ (fun z => (fastPoleRatio g E).denominator t z.2) y := by
        change AnalyticAt ℂ
          (fun z => fastThetaCoeff g (otherMixedClock 0) ((fastSlotEquiv g).symm t).1) y
        exact analyticAt_const
      exact hcoeff.mul (smallRetire_analyticAt_eval_fst t y)
    have hsum : AnalyticAt ℂ (fun z => ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) y :=
      Finset.analyticAt_fun_sum _ fun t _ => hterm t
    exact analyticAt_const.add hsum
  have heq : (fun z => smallInverseUnitAt g E z) = fun z =>
      (1 + ∑ t, (fastPoleRatio g E).denominator t z.2 * z.1 t) /
        (g.ratioUnit E z.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t z.2 * z.1 t)) := by
    funext z
    rfl
  rw [heq]
  exact hdenAt.div hdivDen hden

/-- Stage-true presentation rooms grow with the slot radius. -/
private theorem smallRetire_presWide_mono {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E)
    (ε r r' ν : ℝ) (stage : Bool) (p : ℤ) (hr : r ≤ r') :
    smallPresWideRoom G g Y ε r ν stage p ⊆ smallPresWideRoom G g Y ε r' ν stage p := by
  intro y hy
  simp only [smallPresWideRoom, Set.mem_setOf_eq] at hy ⊢
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hy
  exact ⟨h1, h2, fun t => lt_of_lt_of_le (h3 t) (by linarith), h4, h5, h6, h7⟩

/-- A point of the presentation room, with its own coefficient point, lies in the joint room. -/
private theorem smallRetire_joint_of_pres {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (G : MixedTreeCoefficients S) (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E)
    (ε r ν : ℝ) (p : ℤ) {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hy : y ∈ smallPresWideRoom G g Y ε r ν true p) :
    (y, fastCoefficientPoint Y y.2) ∈ smallJointWideRoom G g Y ε r ν true p := by
  simp only [smallPresWideRoom, smallJointWideRoom, Set.mem_setOf_eq] at hy ⊢
  exact hy

/-- The truncation fraction `min ε ((N + 1/2) / 2^p)` has the truncation degree `min N ⌊ε 2^p⌋`. -/
private theorem smallRetire_truncation (ε : ℝ) (hε : 0 < ε) (N : ℕ) (p : ℤ) :
    0 < min ε (((N : ℝ) + 1 / 2) / (2 : ℝ) ^ p) ∧
      fastGevreyDegree (min ε (((N : ℝ) + 1 / 2) / (2 : ℝ) ^ p)) p =
        min N (fastGevreyDegree ε p) := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ p := zpow_pos (by norm_num) p
  refine ⟨lt_min hε (div_pos (by positivity) h2), ?_⟩
  have hmul : min ε (((N : ℝ) + 1 / 2) / (2 : ℝ) ^ p) * (2 : ℝ) ^ p =
      min (ε * (2 : ℝ) ^ p) ((N : ℝ) + 1 / 2) := by
    rw [min_mul_of_nonneg _ _ h2.le]
    congr 1
    exact div_mul_cancel₀ _ h2.ne'
  have hfloor : ⌊(N : ℝ) + 1 / 2⌋₊ = N := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> norm_num
  unfold fastGevreyDegree
  rw [hmul, Monotone.map_min Nat.floor_mono, hfloor, min_comm]

/-- The retirement head with truncation degree `min N ⌊ε' 2^p⌋` is the stage-true presentation value whose
truncation fraction `ε''` has that degree. Source: `08-mixed.tex:1166–1183`. -/
private theorem smallRetire_head_eq_value {A : PrimitiveFlagMap (.mixed S C) D} {E : FlagChartExtension D}
    (g : MixedUnbalancedGeometry A 0) (Y : MixedChartData A E) (word : List (Fin a))
    (ε ε' ε'' ν : ℝ) (p : ℤ) (N : ℕ)
    (hdeg : fastGevreyDegree ε'' p = min N (fastGevreyDegree ε' p)) :
    smallRetirementHead g Y word ε' ν p N = smallValue g Y word ε ε'' ν true p := by
  funext y
  unfold smallRetirementHead smallValue
  congr 1
  funext v
  unfold smallValueShift smallTrueBaseAt smallBaseValueAt
  rw [← hdeg]
  simp

/-- The stage-true retirement head is holomorphic on the wide room of slot radius `7/8` of the slot radius.
The head at truncation degree `min N ⌊κ.gevrey 2^p⌋` is the presentation value of a constants record whose
truncation fraction has the same degree, so the wide-room theorem applies. Source: `08-mixed.tex:1130–1135,1166–1183`. -/
private theorem smallRetire_head_analytic {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (ν : ℝ) (p : ℤ) (N : ℕ) :
    AnalyticOnNhd ℂ (smallRetirementHead g (fastChartData A) word κ.gevrey ν p N)
        (smallPresWideRoom G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p) := by
  obtain ⟨hpos, hdeg⟩ := smallRetire_truncation κ.gevrey κ.gevrey_pos N p
  let κ' : MixedSmallConstants g G :=
    { κ with
      gevrey := min κ.gevrey (((N : ℝ) + 1 / 2) / (2 : ℝ) ^ p)
      gevrey_pos := hpos
      gevrey_small := le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) (Real.exp_pos _).le) κ.gevrey_small }
  have hval := smallRetire_head_eq_value g (fastChartData A) word κ.cutoff κ.gevrey κ'.gevrey ν p N hdeg
  rw [hval]
  refine (smallValue_analytic_wide G g I κ' word ν true p).mono ?_
  exact smallRetire_presWide_mono G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) κ.slot ν true p
    (by linarith [κ.slot_pos])

/-- The retirement tail, as a function of the joint variables, is analytic at each point of the joint room.
Its factors are the charge, the clock prefactors, the inverse unit and ratio, and the damping series, which
are analytic on the damping room. Source: `08-mixed.tex:1166–1183`. -/
private theorem smallRetire_tail_joint_analyticAt {A : PrimitiveFlagMap (.mixed S C) D}
    {E : FlagChartExtension D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (Y : MixedChartData A E) (ν : ℝ) (N J : ℕ) (p : ℤ)
    {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S}
    (hq : q ∈ smallJointWideRoom G g Y κ.cutoff κ.slot ν true p) :
    AnalyticAt ℂ (fun z => smallTrueTailAt g E ν N J z.1 z.2) q := by
  by_cases hν : ν ∈ smallChargeSet S
  swap
  · have hzero : (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S => smallTrueTailAt g E ν N J z.1 z.2) = fun _ => 0 := by
      funext z
      simp [smallTrueTailAt, hν]
    rw [hzero]
    exact analyticAt_const
  have hνnonneg := smallRetire_chargeSet_nonneg I hν
  rcases hq with ⟨hordinary, hcoeff, hslots, hnum, hden, -, -⟩
  have hbaseSlot (s : FastSlot m) (hs : s.Valid g) :
      AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 s hs) q :=
    smallRetire_baseSlotAt_analyticAt g s hs
  have hD : AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 .shift trivial) q :=
    hbaseSlot .shift trivial
  have hchargeSlot : AnalyticAt ℂ (fun z => fastSlotAt g z.1.1 .charge trivial) q :=
    hbaseSlot .charge trivial
  have htheta (c : Fin 2) : AnalyticAt ℂ (fun z => smallTheta g c z.1.1) q := by
    unfold smallTheta
    apply Finset.analyticAt_fun_sum
    intro t _
    exact analyticAt_const.mul (smallRetire_analyticAt_baseCoord g t)
  have hdenCorr : 1 + smallTheta g (otherMixedClock 0) q.1.1 ≠ 0 := by
    have hcorr : 1 + ∑ t, (fastPoleRatio g E).denominator t q.1.2 * q.1.1 t ≠ 0 := hden
    simpa [smallTheta, fastPoleRatio] using hcorr
  have hfactor (c : Fin 2) : AnalyticAt ℂ
      (fun z => (g.leadingCoeff c : ℂ) * (1 + smallTheta g c z.1.1)) q := by
    exact analyticAt_const.mul (analyticAt_const.add (htheta c))
  have hleadInv (c : Fin 2) : AnalyticAt ℂ
      (fun z => fastSlotAt g z.1.1 (.leadInverse c) trivial) q :=
    hbaseSlot (.leadInverse c) trivial
  have hprefactor (l : ℕ) : AnalyticAt ℂ
      (fun z => smallClockPrefactor g ν l z.1.1) q := by
    have hthetaFactor : AnalyticAt ℂ
        (fun z => 1 + smallTheta g (otherMixedClock 0) z.1.1) q :=
      analyticAt_const.add (htheta (otherMixedClock 0))
    have hthetaInv := hthetaFactor.inv hdenCorr
    have hleadInvConst : AnalyticAt ℂ
        (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => ((g.leadingCoeff (otherMixedClock 0) : ℂ)⁻¹)) q :=
      analyticAt_const
    have hother := hthetaInv.mul hleadInvConst |>.mul (hleadInv (otherMixedClock 0))
    have hleft := (hfactor 0).pow (l + mixedSmallInverseShift S ν)
    have hlead := (hleadInv 0).pow (smallLeadPower S ν - (l + mixedSmallInverseShift S ν))
    have hright := hother.pow (mixedSmallInverseShift S ν)
    let pref : (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S) → ℂ :=
      (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S => (g.leadingCoeff 0 : ℂ) * (1 + smallTheta g 0 z.1.1)) ^
          (l + mixedSmallInverseShift S ν) *
        (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S => fastSlotAt g z.1.1 (.leadInverse 0) trivial) ^
          (smallLeadPower S ν - (l + mixedSmallInverseShift S ν)) *
        (((fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => (1 + smallTheta g (otherMixedClock 0) z.1.1)⁻¹) *
            (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
              MixedCoefficientPoint S => ((g.leadingCoeff (otherMixedClock 0) : ℂ)⁻¹)) *
          (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => fastSlotAt g z.1.1 (.leadInverse (otherMixedClock 0)) trivial)) ^
          mixedSmallInverseShift S ν)
    have hprod : AnalyticAt ℂ pref q := by
      dsimp [pref]
      exact (hleft.mul hlead).mul hright
    have heq : (fun z => smallClockPrefactor g ν l z.1.1) = pref := by
      funext z
      simp [pref, smallClockPrefactor, mul_inv, mul_assoc]
    exact heq ▸ hprod
  have hcharge : AnalyticAt ℂ (fun z => smallChargeFactor g ν z.1.1) q := by
    by_cases hzero : ν = 0
    · simpa [smallChargeFactor, hzero] using
        (analyticAt_const : AnalyticAt ℂ
          (fun _ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
            MixedCoefficientPoint S => (1 : ℂ)) q)
    · simpa [smallChargeFactor, hzero] using hchargeSlot
  have hU : AnalyticAt ℂ (fun z => smallInverseUnitAt g E z.1) q :=
    (smallRetire_inverseUnit_analyticAt g Y hordinary hnum).comp analyticAt_fst
  have hh : AnalyticAt ℂ (fun z => smallInverseRatio g E z.1) q :=
    (smallRetire_inverseRatio_analyticAt g Y hordinary hnum).comp analyticAt_fst
  have hDsmall : ‖fastSlotAt g q.1.1 .shift trivial‖ < 1 / 2 := by
    have hslot := hslots (fastSlotEquiv g ⟨.shift, trivial⟩)
    have hbound : 2 * κ.slot ≤ 1 / 8 := by nlinarith [κ.slot_le]
    calc
      ‖fastSlotAt g q.1.1 .shift trivial‖ < 2 * κ.slot := hslot
      _ ≤ 1 / 8 := hbound
      _ < 1 / 2 := by norm_num
  have hpolyRoom : (fastSlotAt g q.1.1 .shift trivial, q.2) ∈
      mixedSmallDampingRoom G (64 * mixedContourBase (mixedRoomData S)) := ⟨hDsmall, hcoeff⟩
  have hdamp (l : ℕ) (e : ℤ) : AnalyticAt ℂ
      (fun z => mixedSmallDampingSeries S ν l e (fastSlotAt g z.1.1 .shift trivial, z.2)) q := by
    have hpair : AnalyticAt ℂ
        (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S =>
          (fastSlotAt g z.1.1 .shift trivial, z.2)) q :=
      hD.prod analyticAt_snd
    exact AnalyticAt.comp (f := fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S => (fastSlotAt g z.1.1 .shift trivial, z.2))
      ((I.charges.analytic ν hνnonneg l e) _ hpolyRoom) hpair
  have hinner (l : ℕ) : AnalyticAt ℂ
      (fun z => ∑ r ∈ Finset.range (J - N),
        mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + r))
          (fastSlotAt g z.1.1 .shift trivial, z.2) * smallInverseRatio g E z.1 ^ r) q := by
    apply Finset.analyticAt_fun_sum
    intro r _
    exact (hdamp l (mixedSmallInverseIndex S ν (N + 1 + r))).mul (hh.pow r)
  have hsum : AnalyticAt ℂ
      (fun z => ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z.1.1 *
          (smallInverseUnitAt g E z.1 ^ (N + 1) *
            ∑ r ∈ Finset.range (J - N),
              mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + r))
                (fastSlotAt g z.1.1 .shift trivial, z.2) * smallInverseRatio g E z.1 ^ r)) q := by
    apply Finset.analyticAt_fun_sum
    intro l _
    exact (hprefactor l).mul ((hU.pow (N + 1)).mul (hinner l))
  have hformula := hcharge.mul hsum
  have heq : (fun z : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S => smallTrueTailAt g E ν N J z.1 z.2) = fun z =>
      smallChargeFactor g ν z.1.1 * ∑ l ∈ Finset.range (mixedSmallClusterBound S ν),
        smallClockPrefactor g ν l z.1.1 *
          (smallInverseUnitAt g E z.1 ^ (N + 1) *
            ∑ r ∈ Finset.range (J - N),
              mixedSmallDampingSeries S ν l (mixedSmallInverseIndex S ν (N + 1 + r))
                (fastSlotAt g z.1.1 .shift trivial, z.2) * smallInverseRatio g E z.1 ^ r) := by
    funext z
    simp [smallTrueTailAt, hν]
  rw [heq]
  exact hformula

/-- The stage-true retirement tail is holomorphic on the wide room of slot radius `7/8` of the slot radius.
Source: `08-mixed.tex:1130–1135,1166–1183`. -/
private theorem smallRetire_tail_analytic {A : PrimitiveFlagMap (.mixed S C) D} (G : MixedTreeCoefficients S)
    (g : MixedUnbalancedGeometry A 0) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G)
    (word : List (Fin a)) (ν : ℝ) (p : ℤ) (N : ℕ) :
    AnalyticOnNhd ℂ (smallRetirementTail g (fastChartData A) word κ.gevrey ν p N)
        (smallPresWideRoom G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p) := by
  let V := (ℂ × ℂ) × MixedCoefficientPoint S
  let Ψ : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V →
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S := fun q =>
    ((smallSlotShift g ν q.2.1 q.1.1, q.1.2), fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2)
  let O : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V) :=
    {q | q.1.2 ∈ (fastChartData A).ordinaryDomain}
  let U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V) :=
    {q | q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      Ψ q ∈ smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p}
  let Fq : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V → ℂ := fun q =>
    smallTrueTailAt g (fastExtension D) ν N (fastGevreyDegree κ.gevrey p)
      (smallSlotShift g ν q.2.1 q.1.1, q.1.2) (fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2)
  have hΨ : ∀ q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V,
      q.1.2 ∈ (fastChartData A).ordinaryDomain → AnalyticAt ℂ Ψ q := by
    intro q hq
    have h := smallValue_shiftPoint_analyticAt g (fastChartData A) ν hq
    simpa [Ψ] using h
  have hOopen : IsOpen O :=
    (isOpen_mixedChartData_ordinaryDomain (fastChartData A)).preimage
      (continuous_snd.comp continuous_fst)
  have hPsiCont : ContinuousOn Ψ O := fun q hq => (hΨ q hq).continuousAt.continuousWithinAt
  have hJointOpen := smallRetire_jointTrue_isOpen G g I (fastChartData A) κ.cutoff κ.slot ν p
  have hUopen : IsOpen U := by
    dsimp [U]
    exact hPsiCont.isOpen_inter_preimage hOopen hJointOpen
  have hF : AnalyticOnNhd ℂ Fq U := by
    intro q hq
    rcases hq with ⟨hOrd, hroom⟩
    have hbaseAt := smallRetire_tail_joint_analyticAt G g I κ (fastChartData A) ν N
      (fastGevreyDegree κ.gevrey p) p hroom
    have hcomp : AnalyticAt ℂ
        (fun z => smallTrueTailAt g (fastExtension D) ν N (fastGevreyDegree κ.gevrey p)
          (Ψ z).1 (Ψ z).2) q :=
      AnalyticAt.comp (g := fun w : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          MixedCoefficientPoint S =>
        smallTrueTailAt g (fastExtension D) ν N (fastGevreyDegree κ.gevrey p) w.1 w.2)
        (f := Ψ) hbaseAt (hΨ q hOrd)
    exact hcomp
  have hjet := analyticOnNhd_mixedOutputJet_param (C := C) word hUopen hF
  intro y hy
  have hOrdY : y.2 ∈ (fastChartData A).ordinaryDomain := by
    simp only [smallPresWideRoom, Set.mem_setOf_eq] at hy
    exact hy.1
  have hyJ : (y, fastCoefficientPoint (fastChartData A) y.2) ∈
      smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p :=
    smallRetire_joint_of_pres G g (fastChartData A) κ.cutoff κ.slot ν p
      (smallRetire_presWide_mono G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) κ.slot ν true p
        (by linarith [κ.slot_pos]) hy)
  have hPsiZero : Ψ (y, (0 : V)) = (y, fastCoefficientPoint (fastChartData A) y.2) := by
    simp [Ψ, smallRetire_smallSlotShift_zero]
  have hyU : (y, (0 : V)) ∈ U := by
    change y.2 ∈ (fastChartData A).ordinaryDomain ∧
      Ψ (y, (0 : V)) ∈ smallJointWideRoom G g (fastChartData A) κ.cutoff κ.slot ν true p
    exact ⟨hOrdY, by rw [hPsiZero]; exact hyJ⟩
  have hAt := hjet (y, (0 : V)) hyU
  have hzeroMap : AnalyticAt ℂ
      (fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => (z, (0 : V))) y :=
    analyticAt_id.prod analyticAt_const
  have hcompT : AnalyticAt ℂ
      ((fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V =>
        mixedOutputJet C (fun v => Fq (q.1, v)) word q.2) ∘ (fun z => (z, (0 : V)))) y :=
    AnalyticAt.comp (f := fun z : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => (z, (0 : V)))
      hAt hzeroMap
  have heqT : smallRetirementTail g (fastChartData A) word κ.gevrey ν p N =
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × V =>
        mixedOutputJet C (fun v => Fq (q.1, v)) word q.2) ∘ (fun z => (z, (0 : V))) := by
    funext z
    rfl
  rw [heqT]
  exact hcompT

/-- The head and the tail jets at the retirement transition are holomorphic on the stage-true wide room of slot radius
`7/8` of the room's (slots below `7/4` of the slot radius). Source: `08-mixed.tex:1130–1135,1166–1183`.

Proof sketch. As `fastRetirementHead_chart_analytic` and `fastRetirementTail_chart_analytic`
(FastBinTransitionEstimate.lean:6536,7188) and as `smallValue_analytic_wide` (SmallValueAnalytic.lean:1978), whose
stage-true branch is the same expression with the bin's degree: `smallTrueBaseAt` and `smallTrueTailAt` are finite sums
of products of slots, `smallChargeFactor`, `smallClockPrefactor`, `smallInverseUnitAt`, `smallInverseRatio` (the
denominator `ratioUnit · (1 + θ)` is nonzero on the room) and `mixedSmallDampingSeries` (analytic on
`mixedSmallDampingRoom G (64 β)`, `mixedSmall_dampingSeries_analytic_bound` with `I.normal`; the shift slot is below
`7/4 · κ.slot ≤ 7/64 < 1/2`), so they are jointly holomorphic in `(y, pt)` on the joint room; compose with the shift
(`smallValue_shiftPoint_analyticAt`) and take the word jet in `v` at `0` (the jet of a jointly holomorphic function is
holomorphic in the parameter, as `fastRetirementHead_chart_analytic`). -/
theorem smallRetirement_analytic {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) (I : MixedSmallInputs G) (κ : MixedSmallConstants g G) (word : List (Fin a))
    (ν : ℝ) (p : ℤ) (N : ℕ) :
    AnalyticOnNhd ℂ (smallRetirementHead g (fastChartData A) word κ.gevrey ν p N)
        (smallPresWideRoom G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p) ∧
      AnalyticOnNhd ℂ (smallRetirementTail g (fastChartData A) word κ.gevrey ν p N)
        (smallPresWideRoom G g (fastChartData A) κ.cutoff (7 / 8 * κ.slot) ν true p) := by
  exact ⟨smallRetire_head_analytic G g I κ word ν p N, smallRetire_tail_analytic G g I κ word ν p N⟩

end Hilbert16.MixedLayers
