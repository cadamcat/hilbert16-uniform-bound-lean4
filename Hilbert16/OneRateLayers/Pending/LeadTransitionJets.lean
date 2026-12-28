import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.ExtractedArray
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerBoxRoom
import Hilbert16.OneRateLayers.LayerChartDefs
import Hilbert16.OneRateLayers.LayerPlan
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawJet
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.AnalyticStepBound
import Hilbert16.OneRateLayers.Pending.AnalyticStepDecay
import Hilbert16.OneRateLayers.Pending.ExtractAnalytic
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagScalesAnalytic
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.GevreyWeightedSum
import Hilbert16.OneRateLayers.Pending.LatePointMotion
import Hilbert16.OneRateLayers.Pending.LayerBoxRoomGerm
import Hilbert16.OneRateLayers.Pending.LayerCentralAnalytic
import Hilbert16.OneRateLayers.Pending.LayerClockPrimary
import Hilbert16.OneRateLayers.Pending.LayerJetGevreyWide
import Hilbert16.OneRateLayers.Pending.LayerLeadIndex
import Hilbert16.OneRateLayers.Pending.LayerNodesPos
import Hilbert16.OneRateLayers.Pending.LeadChildIdentity
import Hilbert16.OneRateLayers.Pending.LeadFringeClock
import Hilbert16.OneRateLayers.Pending.LeadFringeScales
import Hilbert16.OneRateLayers.Pending.LeadSoftBound
import Hilbert16.OneRateLayers.Pending.LeadTransitionValue
import Hilbert16.OneRateLayers.Pending.LogAbsorb
import Hilbert16.OneRateLayers.Pending.PolarizedJetBound
import Hilbert16.OneRateLayers.Pending.ProportionPos
import Hilbert16.OneRateLayers.Pending.RestrictClockBound
import Hilbert16.OneRateLayers.Pending.SqrtNear
import Hilbert16.OneRateLayers.Pending.ThetaMotionPoly
import Hilbert16.OneRateLayers.Pending.WeightedBidisk
import Hilbert16.OneRateLayers.PlanRoom
/-!
# Transitions of a layer jet at the leading band
-/

set_option maxHeartbeats 12000000

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}

private theorem layerComplexLayout_complexify {C : LayerCertificate K S} (x : Space a) :
    layerComplexLayout C (complexify x) =
      (((C.layout x).1 : ℂ), layerBoundedArguments C x) := by
  classical
  have hdecomp : x = ∑ j : Fin a, x j • (Pi.single j 1 : Space a) := by
    simpa only [← Pi.single_smul', smul_eq_mul, mul_one] using
      (Finset.univ_sum_single x).symm
  have hlayout : C.layout x = ∑ j : Fin a, x j • C.layout (Pi.single j 1) := by
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul]
  let tail3 : Type := ℝ × Space S.ordinaryDimension
  let tail2 : Type := Space S.right.count × tail3
  let tail1 : Type := Space S.left.count × tail2
  let qCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ tail1
  let eCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (Space S.left.count) :=
    (ContinuousLinearMap.fst ℝ (Space S.left.count) tail2).comp
      (ContinuousLinearMap.snd ℝ ℝ tail1)
  let dCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (Space S.right.count) :=
    (ContinuousLinearMap.fst ℝ (Space S.right.count) tail3).comp
      ((ContinuousLinearMap.snd ℝ (Space S.left.count) tail2).comp
        (ContinuousLinearMap.snd ℝ ℝ tail1))
  let zCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (Space S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℝ (Space S.right.count) tail3).comp
        ((ContinuousLinearMap.snd ℝ (Space S.left.count) tail2).comp
          (ContinuousLinearMap.snd ℝ ℝ tail1)))
  let ηCLM : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ]
      (Space S.ordinaryDimension) :=
    (ContinuousLinearMap.snd ℝ ℝ (Space S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℝ (Space S.right.count) tail3).comp
        ((ContinuousLinearMap.snd ℝ (Space S.left.count) tail2).comp
          (ContinuousLinearMap.snd ℝ ℝ tail1)))
  have hcoord (T : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ) :
      ((T (C.layout x) : ℝ) : ℂ) =
        ∑ j, (x j : ℂ) * (T (C.layout (Pi.single j 1)) : ℂ) := by
    rw [hlayout, map_sum]
    simp only [map_smul, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
  let ctail3 : Type := ℂ × ComplexSpace S.ordinaryDimension
  let ctail2 : Type := ComplexSpace S.right.count × ctail3
  let ctail1 : Type := ComplexSpace S.left.count × ctail2
  let qOut : ℂ × LayerBoundedPoint S →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ ctail1
  let eOut : ℂ × LayerBoundedPoint S →L[ℂ] ComplexSpace S.left.count :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count) ctail2).comp
      (ContinuousLinearMap.snd ℂ ℂ ctail1)
  let dOut : ℂ × LayerBoundedPoint S →L[ℂ] ComplexSpace S.right.count :=
    (ContinuousLinearMap.fst ℂ (ComplexSpace S.right.count) ctail3).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) ctail2).comp
        (ContinuousLinearMap.snd ℂ ℂ ctail1))
  let zOut : ℂ × LayerBoundedPoint S →L[ℂ] ℂ :=
    (ContinuousLinearMap.fst ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) ctail3).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) ctail2).comp
          (ContinuousLinearMap.snd ℂ ℂ ctail1)))
  let ηOut : ℂ × LayerBoundedPoint S →L[ℂ] ComplexSpace S.ordinaryDimension :=
    (ContinuousLinearMap.snd ℂ ℂ (ComplexSpace S.ordinaryDimension)).comp
      ((ContinuousLinearMap.snd ℂ (ComplexSpace S.right.count) ctail3).comp
        ((ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count) ctail2).comp
          (ContinuousLinearMap.snd ℂ ℂ ctail1)))
  have hcomponent (Q : ℂ × LayerBoundedPoint S →L[ℂ] ℂ)
      (T : LayerArguments S.left.count S.right.count S.ordinaryDimension →L[ℝ] ℝ)
      (hdir : ∀ v, Q (layerDirection v) = (T v : ℂ)) :
      Q (layerComplexLayout C (complexify x)) =
        ∑ j, (x j : ℂ) * (T (C.layout (Pi.single j 1)) : ℂ) := by
    unfold layerComplexLayout
    rw [map_sum]
    simp only [complexify, map_smul, hdir, smul_eq_mul]
  apply Prod.ext
  · change qOut (layerComplexLayout C (complexify x)) = ((C.layout x).1 : ℂ)
    exact (hcomponent qOut qCLM (by intro v; simp [qOut, qCLM, layerDirection])).trans
      (hcoord qCLM).symm
  · apply Prod.ext
    · ext i
      change ((ContinuousLinearMap.proj i).comp eOut)
          (layerComplexLayout C (complexify x)) = (complexify ((C.layout x).2.1)) i
      simpa [complexify, eOut, eCLM, layerDirection, layerBoundedDirection] using
        (hcomponent ((ContinuousLinearMap.proj i).comp eOut)
          ((ContinuousLinearMap.proj i).comp eCLM) (by
            intro v
            simp [eOut, eCLM, layerDirection, layerBoundedDirection, complexify])).trans
          (hcoord ((ContinuousLinearMap.proj i).comp eCLM)).symm
    · apply Prod.ext
      · ext i
        change ((ContinuousLinearMap.proj i).comp dOut)
            (layerComplexLayout C (complexify x)) = (complexify ((C.layout x).2.2.1)) i
        simpa [complexify, dOut, dCLM, layerDirection, layerBoundedDirection] using
          (hcomponent ((ContinuousLinearMap.proj i).comp dOut)
            ((ContinuousLinearMap.proj i).comp dCLM) (by
              intro v
              simp [dOut, dCLM, layerDirection, layerBoundedDirection, complexify])).trans
            (hcoord ((ContinuousLinearMap.proj i).comp dCLM)).symm
      · apply Prod.ext
        · change zOut (layerComplexLayout C (complexify x)) =
            ((C.layout x).2.2.2.1 : ℂ)
          simpa [zOut, zCLM, layerDirection, layerBoundedDirection] using
            (hcomponent zOut zCLM (by
              intro v
              simp [zOut, zCLM, layerDirection, layerBoundedDirection, complexify])).trans
              (hcoord zCLM).symm
        · ext i
          change ((ContinuousLinearMap.proj i).comp ηOut)
              (layerComplexLayout C (complexify x)) = (complexify ((C.layout x).2.2.2.2)) i
          simpa [complexify, ηOut, ηCLM, layerDirection, layerBoundedDirection] using
            (hcomponent ((ContinuousLinearMap.proj i).comp ηOut)
              ((ContinuousLinearMap.proj i).comp ηCLM) (by
                intro v
                simp [ηOut, ηCLM, layerDirection, layerBoundedDirection, complexify])).trans
              (hcoord ((ContinuousLinearMap.proj i).comp ηCLM)).symm

private theorem layerBoxMargin_pos {C : LayerCertificate K S} (hC : B.Compatible C)
    {A : PrimitiveFlagMap (.layer S C) D} :
    0 < layerBoxMargin B A := by
  classical
  have hmem := germ_mem_layerBoxRoom B hC (layerChartData A)
  have hmem2 : layerBoundedPointAt (layerChartData A) (fun j : Fin n => (b j : ℂ)) ∈
      layerBoundedBox S (B.amplitude - layerBoxMargin B A) (B.inputRadius - layerBoxMargin B A)
        (B.parameterRadius - layerBoxMargin B A) := hmem.2
  have hYval : (fun j => ((layerChartData A).bounded j).value (complexify b)) =
      complexify (A.boundedArguments b) := by
    funext j
    have h := ((layerChartData A).bounded j).real_agreement b
      (Metric.mem_ball_self (layerChartExtension A).radius_positive)
    rw [show complexify (A.boundedArguments b) j = ((A.boundedArguments b j : ℝ) : ℂ) from rfl]
    rw [h]
  have hw : layerBoundedPointAt (layerChartData A) (complexify b) =
      layerBoundedArguments C (A.boundedArguments b) := by
    unfold layerBoundedPointAt
    rw [hYval, layerComplexLayout_complexify]
  have hbox : layerBoundedArguments C (A.boundedArguments b) ∈
      layerBoundedBox S (B.amplitude - layerBoxMargin B A) (B.inputRadius - layerBoxMargin B A)
        (B.parameterRadius - layerBoxMargin B A) := by
    rw [← hw]
    exact hmem2
  set w := layerBoundedArguments C (A.boundedArguments b) with hwdef
  simp only [layerBoundedBox, Set.mem_setOf_eq] at hbox
  obtain ⟨h1, h2, h3, h4⟩ := hbox
  have hm0 : 0 ≤ layerBoxMargin B A := le_max_left _ _
  have hA : 0 < min B.amplitude (min B.inputRadius B.parameterRadius) / 2 :=
    half_pos (lt_min B.amplitude_positive (lt_min B.input_positive B.parameter_positive))
  have e1 : 0 < B.amplitude - ‖w.1‖ := by linarith
  have e2 : 0 < B.amplitude - ‖w.2.1‖ := by linarith
  have e3 : 0 < B.inputRadius - ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ := by linarith
  have e4 : 0 < B.parameterRadius - ‖w.2.2.2 - complexify S.base.parameterCenter‖ := by linarith
  have hB : 0 < min (min (B.amplitude - ‖w.1‖) (B.amplitude - ‖w.2.1‖))
      (min (B.inputRadius - ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖)
        (B.parameterRadius - ‖w.2.2.2 - complexify S.base.parameterCenter‖)) :=
    lt_min (lt_min e1 e2) (lt_min e3 e4)
  unfold layerBoxMargin
  dsimp only
  rw [← hwdef]
  exact lt_max_of_lt_right (half_pos (lt_min hA hB))

private theorem lead_sector_membership
    {thr sl thr' sl' TΦ SΦ ηs : ℝ}
    (hthr1 : thr + 1 ≤ thr') (hthrPhi : TΦ + 1 ≤ thr') (hthr2 : 2 ≤ thr')
    (hthrSl : 2 * |sl| * Real.log 2 + 2 ≤ thr')
    (hthrSΦ : 2 * max SΦ 0 * Real.log 2 + 2 ≤ thr')
    (hsl : 2 * sl + 1 ≤ sl' ∨ sl ≤ 0) (hslPhi : 2 * max SΦ 0 + 1 ≤ sl')
    (hηs_half : ηs ≤ 1 / 2) (hηs_nonneg : 0 ≤ ηs)
    {Q0 qp : ℂ} (hQ0re : thr' < Q0.re) (hQ0slope : sl' * Real.log ‖Q0‖ < Q0.re)
    (hqp : ‖qp - Q0‖ ≤ ηs) :
    qp ∈ clockSector thr sl ∧ qp ∈ clockSector TΦ SΦ := by
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ0re1 : 1 < Q0.re := lt_of_le_of_lt (le_trans (by norm_num) hthr2) hQ0re
  have hQ0re2 : 2 ≤ Q0.re := le_of_lt (lt_of_le_of_lt hthr2 hQ0re)
  have hQ0norm2 : 2 ≤ ‖Q0‖ := hQ0re2.trans (Complex.re_le_norm Q0)
  have hlogQ0 : 0 < Real.log ‖Q0‖ := Real.log_pos (lt_of_lt_of_le hQ0re1 (Complex.re_le_norm Q0))
  have hqpre : Q0.re - ηs ≤ qp.re := by
    have h := Complex.re_le_norm (Q0 - qp)
    simp only [Complex.sub_re] at h
    have hqp' : ‖Q0 - qp‖ ≤ ηs := by rw [norm_sub_rev]; exact hqp
    linarith
  have hqpn : ‖Q0‖ - ηs ≤ ‖qp‖ := by
    have h := norm_sub_norm_le Q0 qp
    rw [norm_sub_rev] at h
    linarith
  have hqpupper : ‖qp‖ ≤ ‖Q0‖ + ηs := by
    have h := norm_add_le (qp - Q0) Q0
    have heq : qp - Q0 + Q0 = qp := by ring
    rw [heq] at h
    linarith
  have hqpn1 : 1 < ‖qp‖ := by linarith
  have hqpre0 : 0 < qp.re := by linarith
  have hlogqp : Real.log ‖qp‖ ≤ Real.log ‖Q0‖ + Real.log 2 := by
    have hle : ‖qp‖ ≤ 2 * ‖Q0‖ := by linarith
    calc Real.log ‖qp‖ ≤ Real.log (2 * ‖Q0‖) := Real.log_le_log (by linarith) hle
      _ = Real.log 2 + Real.log ‖Q0‖ := Real.log_mul (by norm_num) (by linarith)
      _ = Real.log ‖Q0‖ + Real.log 2 := by ring
  have hslq : sl * Real.log ‖qp‖ < qp.re := by
    by_cases hsl0 : sl ≤ 0
    · have h1 : sl * Real.log ‖qp‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsl0 (Real.log_nonneg hqpn1.le)
      linarith
    · have hsl0' : 0 < sl := by linarith
      have h2sl : 2 * sl + 1 ≤ sl' := hsl.resolve_right hsl0
      have h2sl' : 2 * sl ≤ sl' := by linarith
      have hmargin : sl * Real.log ‖Q0‖ ≤ Q0.re / 2 := by
        have h2 : sl * Real.log ‖Q0‖ ≤ (sl' * Real.log ‖Q0‖) / 2 := by nlinarith
        linarith
      have hbig : sl * Real.log 2 + ηs < Q0.re / 2 := by
        have h2 : sl * Real.log 2 ≤ |sl| * Real.log 2 := by
          nlinarith [le_abs_self sl, hlog2pos]
        nlinarith
      have h3 : sl * Real.log ‖qp‖ ≤ sl * (Real.log ‖Q0‖ + Real.log 2) :=
        mul_le_mul_of_nonneg_left hlogqp (le_of_lt hsl0')
      nlinarith
  have hPhiq : SΦ * Real.log ‖qp‖ < qp.re := by
    by_cases hsΦ : SΦ ≤ 0
    · have h1 : SΦ * Real.log ‖qp‖ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hsΦ (Real.log_nonneg hqpn1.le)
      linarith
    · have hsΦpos : 0 < SΦ := by linarith
      have h2SΦ : 2 * SΦ ≤ sl' := by
        have h := hslPhi
        rw [max_eq_left hsΦpos.le] at h
        linarith
      have hmargin : SΦ * Real.log ‖Q0‖ ≤ Q0.re / 2 := by
        have h2 : SΦ * Real.log ‖Q0‖ ≤ (sl' * Real.log ‖Q0‖) / 2 := by nlinarith
        linarith
      have hbig : SΦ * Real.log 2 + ηs < Q0.re / 2 := by
        have h2 : SΦ * Real.log 2 ≤ max SΦ 0 * Real.log 2 := by
          rw [max_eq_left hsΦpos.le]
        nlinarith [hthrSΦ]
      have h3 : SΦ * Real.log ‖qp‖ ≤ SΦ * (Real.log ‖Q0‖ + Real.log 2) :=
        mul_le_mul_of_nonneg_left hlogqp hsΦpos.le
      nlinarith
  refine ⟨⟨?_, hslq⟩, ⟨?_, hPhiq⟩⟩
  · linarith
  · linarith

private theorem lead_small_big (Cc Ko AZ : ℝ) (hCc0 : 0 ≤ Cc) (hAZpos : 0 < AZ)
    (h2 : 32 * (Cc + Ko + 1) ≤ AZ) : Cc / 2 + Ko ≤ AZ / 16 := by
  by_cases h : Cc + Ko + 1 ≤ 0
  · have h1 : Cc / 2 + Ko ≤ 0 := by linarith
    have h2' : 0 ≤ AZ / 16 := by linarith
    linarith
  · push_neg at h
    nlinarith

private theorem lead_small_rest (Cc ε Ko A16Z : ℝ) (hCc0 : 0 ≤ Cc) (hε : ε ≤ 1 / 2)
    (hbig : Cc / 2 + Ko ≤ A16Z) : Cc * ε + Ko ≤ A16Z := by
  have h1 : Cc * ε ≤ Cc * (1 / 2) := mul_le_mul_of_nonneg_left hε hCc0
  linarith

private theorem lead_small_fin (AZ AX : ℝ) (hAX0 : 0 ≤ AX) (h : 3 * AZ ≤ 4 * AX) :
    AZ / 8 ≤ AX / 4 := by linarith

private theorem lead_small_lower (AZ AX q : ℝ) (hAZ0 : 0 ≤ AZ) (h : 3 * AZ ≤ 4 * AX)
    (hq : (3 / 4) * AX ≤ q) : (9 / 16) * AZ ≤ q := by linarith

private theorem lead_small_upper (AZ AX q : ℝ) (h : AX ≤ (5 / 4) * AZ) (hq : q ≤ (5 / 4) * AX) :
    q ≤ (25 / 16) * AZ := by linarith

private theorem lead_hprod_bound (E Z A B : ℝ) (hZ : 0 ≤ Z) (hE : 0 ≤ E) (hEZ : E ≤ Z)
    (h1 : A ≤ E * (Z + E)) (h2 : B ≤ Z * E) : A + B ≤ 3 * Z * E := by
  nlinarith

private theorem lead_cpow_close (Zx Zy Zv : ℂ) (Z0 E : ℝ)
    (hZ0 : Z0 = ‖Zv‖) (hZ0pos : 0 < Z0) (hE0 : 0 ≤ E) (hEZ : E ≤ Z0)
    (hx : ‖Zx - Zv‖ ≤ E) (hy : ‖Zy - Zv‖ ≤ E) :
    ‖(Zx * star Zy) ^ (1 / 2 : ℂ) - (Z0 : ℂ)‖ ≤ 3 * E := by
  have hZy : ‖Zy‖ ≤ Z0 + E := by
    have h := norm_add_le (Zy - Zv) Zv
    have he : Zy - Zv + Zv = Zy := by ring
    rw [he] at h
    have hZv : ‖Zv‖ = Z0 := hZ0.symm
    linarith
  have hZvSq : (Z0 : ℂ) ^ 2 = Zv * star Zv := by
    rw [hZ0]
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hprod : ‖Zx * star Zy - Zv * star Zv‖ ≤ 3 * Z0 * E := by
    have hdec : Zx * star Zy - Zv * star Zv = (Zx - Zv) * star Zy + Zv * star (Zy - Zv) := by
      rw [star_sub]; ring
    rw [hdec]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(Zx - Zv) * star Zy‖ ≤ E * (Z0 + E) := by
      rw [norm_mul, norm_star]
      exact mul_le_mul hx hZy (norm_nonneg _) hE0
    have h2 : ‖Zv * star (Zy - Zv)‖ ≤ Z0 * E := by
      rw [norm_mul, norm_star]
      have hZv : ‖Zv‖ = Z0 := hZ0.symm
      rw [hZv]
      exact mul_le_mul_of_nonneg_left hy hZ0pos.le
    exact lead_hprod_bound E Z0 _ _ hZ0pos.le hE0 hEZ h1 h2
  have hsqb := norm_cpow_half_sub_le (Zx * star Zy) hZ0pos
  rw [← hZvSq] at hprod
  refine hsqb.trans ?_
  rw [div_le_iff₀ hZ0pos]
  nlinarith [hprod]

private theorem lead_vars_pt (sq : ℂ) (qnorm Z0 E Pmax A p : ℝ)
    (hp0 : 0 ≤ p) (hpP : p ≤ Pmax) (hA : 0 < A) (hE0 : 0 ≤ E)
    (hEZ24 : 24 * E ≤ Z0)
    (hEpi : E ≤ Real.pi / (12 * (Pmax * A + 1)))
    (hsq : ‖sq - (Z0 : ℂ)‖ ≤ 3 * E)
    (hql : (9 / 16) * A * Z0 ≤ qnorm) (hqu : qnorm ≤ (25 / 16) * A * Z0) :
    |((p : ℂ) * ((A : ℂ) * sq)).im| ≤ Real.pi / 4 ∧
      (1 / 2 * p * qnorm ≤ ((p : ℂ) * ((A : ℂ) * sq)).re ∧
        ((p : ℂ) * ((A : ℂ) * sq)).re ≤ 2 * p * qnorm) := by
  have hsqre_low : Z0 - 3 * E ≤ sq.re := by
    have h := Complex.re_le_norm ((Z0 : ℂ) - sq)
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    have hnorm : ‖(Z0 : ℂ) - sq‖ = ‖sq - (Z0 : ℂ)‖ := norm_sub_rev _ _
    linarith [hsq, h, hnorm]
  have hsqre_up : sq.re ≤ Z0 + 3 * E := by
    have h := Complex.re_le_norm (sq - (Z0 : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at h
    linarith
  have hsqim : |sq.im| ≤ 3 * E := by
    have h := Complex.abs_im_le_norm (sq - (Z0 : ℂ))
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero] at h
    linarith
  have him_eq : ((p : ℂ) * ((A : ℂ) * sq)).im = p * A * sq.im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, add_zero]
    ring
  have hre_eq : ((p : ℂ) * ((A : ℂ) * sq)).re = p * A * sq.re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hPden : 0 < Pmax * A + 1 := by nlinarith
  have h3 : 3 * (p * A) ≤ 3 * (Pmax * A + 1) := by nlinarith
  have hpi : 3 * (Pmax * A + 1) * E ≤ Real.pi / 4 := by
    have h := mul_le_mul_of_nonneg_left hEpi
      (by positivity : (0 : ℝ) ≤ 3 * (Pmax * A + 1))
    have he : 3 * (Pmax * A + 1) * (Real.pi / (12 * (Pmax * A + 1))) = Real.pi / 4 := by
      field_simp
      ring
    linarith [he]
  have h1 : (7 / 8) * Z0 ≤ sq.re := by linarith [hsqre_low, hEZ24]
  have h2 : sq.re ≤ (9 / 8) * Z0 := by linarith [hsqre_up, hEZ24]
  refine ⟨?_, ?_, ?_⟩
  · rw [him_eq, abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg hA.le]
    have h4a : 3 * (p * A) * |sq.im| ≤ 3 * (Pmax * A + 1) * |sq.im| := by
      nlinarith [h3, abs_nonneg sq.im]
    have h4b : 3 * (Pmax * A + 1) * |sq.im| ≤ 3 * (Pmax * A + 1) * (3 * E) := by
      nlinarith [hsqim, hPden]
    have h4 : p * A * |sq.im| ≤ 3 * (Pmax * A + 1) * E := by nlinarith [h4a, h4b]
    linarith
  · rw [hre_eq]
    have hq' : (1 / 2) * p * qnorm ≤ (1 / 2) * p * ((25 / 16) * A * Z0) := by nlinarith [hqu, hp0]
    have hr' : (1 / 2) * p * ((25 / 16) * A * Z0) ≤ p * A * ((7 / 8) * Z0) := by nlinarith [hp0, hA.le]
    have hpm : p * A * ((7 / 8) * Z0) ≤ p * A * sq.re := by
      have h := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp0 hA.le)
      linarith [h]
    linarith [hq', hr', hpm]
  · rw [hre_eq]
    have hq' : 2 * p * ((9 / 16) * A * Z0) ≤ 2 * p * qnorm := by nlinarith [hql, hp0]
    have hr' : p * A * ((9 / 8) * Z0) ≤ 2 * p * ((9 / 16) * A * Z0) := by nlinarith [hp0, hA.le]
    have hpm : p * A * sq.re ≤ p * A * ((9 / 8) * Z0) := by
      have h := mul_le_mul_of_nonneg_left h2 (mul_nonneg hp0 hA.le)
      linarith [h]
    linarith [hq', hr', hpm]

private theorem lead_majorant_summable (G p Λ a : ℝ) (hG : 0 < G) (hp : 0 < p)
    (hpG : 8 * p * G ≤ 1) (hΛ : 1 ≤ Λ) (ha : a ≤ 9 / 8 * p * Λ) (w : ℕ → ℝ)
    (hw0 : ∀ d : ℕ, 0 ≤ w d) (hw2 : ∀ d : ℕ, w d ≤ 2)
    (hwdec : ∀ d : ℕ, a ≤ (d : ℝ) → w d ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (a - d))) :
    Summable (fun d : ℕ => G ^ (d + 1) * (d.factorial : ℝ) * (2 / Λ) ^ d * w d) := by
  obtain ⟨S, hS⟩ := gevrey_weighted_sum_bound G p 1 0 hG hp hpG one_pos
  have h := hS Λ a w hΛ ha (fun d => ⟨hw0 d, hw2 d⟩) hwdec
  simpa [pow_zero, mul_one, Nat.cast_zero, add_zero] using h.1

private theorem analyticAt_complexOrdinaryPart' (x : ComplexSpace (n + k)) :
    AnalyticAt ℂ complexOrdinaryPart x := by
  apply analyticAt_pi_iff.mpr
  intro j
  exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + k) => ℂ)
    (Fin.castAdd k j)).analyticAt x

private theorem leadBounded_analyticOnNhd {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) :
    AnalyticOnNhd ℂ (fun w : ComplexSpace n => layerBoundedPointAt Y w) Y.ordinaryDomain := by
  intro w hw
  have hbounded : ∀ j, AnalyticAt ℂ (fun z : ComplexSpace n => (Y.bounded j).value z) w :=
    fun j => (Y.bounded j).analytic w (Set.mem_iInter.mp hw.2 j)
  have hboundedValues : AnalyticAt ℂ
      (fun z : ComplexSpace n => fun j => (Y.bounded j).value z) w :=
    analyticAt_pi_iff.mpr hbounded
  let layoutCLM : ComplexSpace a →L[ℂ] ℂ × LayerBoundedPoint S :=
    LinearMap.toContinuousLinearMap
      { toFun := layerComplexLayout C
        map_add' := by
          intro x y
          simp [layerComplexLayout, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro c x
          simp [layerComplexLayout, Finset.smul_sum, smul_smul] }
  have hlayout : AnalyticAt ℂ (fun z : ComplexSpace n =>
      layerComplexLayout C (fun j => (Y.bounded j).value z)) w :=
    layoutCLM.analyticAt _ |>.comp hboundedValues
  exact analyticAt_snd.comp hlayout

private theorem leadClock_analyticOnNhd {C : LayerCertificate K S}
    {A : PrimitiveFlagMap (.layer S C) D}
    {E : FlagChartExtension D} (Y : LayerChartData A E) :
    AnalyticOnNhd ℂ (fun x : ComplexSpace (n + k) =>
        flagComplexClock E (A.clockExpression 0) Y.clock x)
      {x | complexOrdinaryPart x ∈ E.domain ∩ Y.clock.domain} := by
  intro x hx
  have hsum : AnalyticAt ℂ (fun x : ComplexSpace (n + k) =>
      ∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales E x l) x :=
    Finset.analyticAt_fun_sum _ (fun l _ =>
      analyticAt_const.mul ((analyticOnNhd_flagScales E l) x hx.1))
  have hclock : AnalyticAt ℂ (fun x : ComplexSpace (n + k) =>
      Y.clock.value (complexOrdinaryPart x)) x :=
    (Y.clock.analytic _ hx.2).comp (analyticAt_complexOrdinaryPart' x)
  unfold flagComplexClock
  exact hsum.add hclock

private theorem leadChargeDeriv_analytic {c : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ}
    (hc : ∀ k l j, AnalyticOnNhd ℂ (c k l j)
      (layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)))
    (v : LayerArguments S.left.count S.right.count S.ordinaryDimension) (k l j : ℕ) :
    AnalyticOnNhd ℂ (layerChargeDerivative v c k l j)
      (layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  intro w hw
  have h1 : AnalyticAt ℂ (fun w => c k l j w) w := hc k l j w hw
  have h2 : AnalyticAt ℂ (fun w => c k l (j - 1) w) w := hc k l (j - 1) w hw
  have h3 : AnalyticAt ℂ (fun w => fderiv ℂ (c k l j) w) w := h1.fderiv
  have h4 : AnalyticAt ℂ (fun w => fderiv ℂ (c k l j) w (layerBoundedDirection v)) w :=
    ((ContinuousLinearMap.apply ℂ ℂ (layerBoundedDirection v)).analyticAt
      (fderiv ℂ (c k l j) w)).comp h3
  have h5 : AnalyticAt ℂ (fun w => (if j = 0 then (0 : ℂ)
      else ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) w)) w := by
    split_ifs with hj
    · simpa using analyticAt_const
    · exact analyticAt_const.mul h2
  unfold layerChargeDerivative
  exact (analyticAt_const.mul ((analyticAt_const.mul h1).add h5)).add h4

private theorem leadJetCoeff_analytic (X : LayerChargeDescription Φ)
    {C : LayerCertificate K S} (word : List (Fin a)) :
    ∀ κ ℓ d : ℕ, AnalyticOnNhd ℂ (fun w : LayerBoundedPoint S =>
        layerJetCoefficient C word X.coefficient κ ℓ d w)
      (layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) := by
  induction word with
  | nil =>
      intro κ ℓ d
      simpa only [layerJetCoefficient] using X.analytic κ ℓ d
  | cons j rest ih =>
      intro κ ℓ d
      simpa only [layerJetCoefficient] using
        (leadChargeDeriv_analytic (fun k l j' => ih k l j')
          (C.layout (Pi.single j 1)) κ ℓ d)

private theorem leadCoeff_analyticOnNhd (X : LayerChargeDescription Φ)
    {C : LayerCertificate K S} {A : PrimitiveFlagMap (.layer S C) D} {E : FlagChartExtension D}
    (Y : LayerChartData A E) (word : List (Fin a)) (κ ℓ d : ℕ) :
    AnalyticOnNhd ℂ (fun w : ComplexSpace n =>
        layerJetCoefficient C word X.coefficient κ ℓ d (layerBoundedPointAt Y w))
      {w | w ∈ Y.ordinaryDomain ∧
        layerBoundedPointAt Y w ∈
          layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)} := by
  intro w hw
  exact ((leadJetCoeff_analytic X word) κ ℓ d _ hw.2).comp (leadBounded_analyticOnNhd Y w hw.1)

private theorem lead_min_inv_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 / min (min a b) 1 ≤ 1 / a + 1 / b + 1 := by
  rcases le_total (min a b) 1 with h | h
  · rw [min_eq_left h]
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]
      have h1 : 0 < 1 / a := one_div_pos.mpr ha
      have h2 : 0 < 1 / b := one_div_pos.mpr hb
      linarith
    · rw [min_eq_right hab]
      have h1 : 0 < 1 / a := one_div_pos.mpr ha
      have h2 : 0 < 1 / b := one_div_pos.mpr hb
      linarith
  · rw [min_eq_right h]
    have h1 : 0 < 1 / a := one_div_pos.mpr ha
    have h2 : 0 < 1 / b := one_div_pos.mpr hb
    linarith

private theorem lead_inv_rho_term {C W Z0 ε r : ℝ} (k : ℕ) (hC : 1 ≤ C) (hWpos : 0 < W)
    (hε : 0 < ε) (hW2 : W ≤ 2 * (1 + r ^ 2)) (hZ1 : 1 + Z0 ≤ 1 + r ^ 2) (hZ0 : 0 ≤ Z0)
    (hr : 0 ≤ r) :
    1 / (ε / ((C * W) ^ (k + 1) * (1 + Z0))) ≤
      C ^ (k + 1) * 2 ^ (k + 1) / ε * (1 + r) ^ (2 * (k + 2)) := by
  have hCWpos : 0 < C * W := mul_pos (by linarith) hWpos
  have hdenpos : 0 < (C * W) ^ (k + 1) * (1 + Z0) :=
    mul_pos (pow_pos hCWpos _) (by linarith)
  have hbase : 1 + r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
  have hpow : (1 + r ^ 2) ^ (k + 2) ≤ (1 + r) ^ (2 * (k + 2)) := by
    have h1 : (1 + r ^ 2) ^ (k + 2) ≤ ((1 + r) ^ 2) ^ (k + 2) :=
      pow_le_pow_left₀ (by positivity) hbase _
    simpa only [pow_mul] using h1
  have hnum : (C * W) ^ (k + 1) * (1 + Z0) ≤
      C ^ (k + 1) * 2 ^ (k + 1) * (1 + r) ^ (2 * (k + 2)) := by
    have hWp : (C * W) ^ (k + 1) ≤ (C * (2 * (1 + r ^ 2))) ^ (k + 1) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have hp2 : (C * (2 * (1 + r ^ 2))) ^ (k + 1) =
        C ^ (k + 1) * 2 ^ (k + 1) * (1 + r ^ 2) ^ (k + 1) := by
      rw [mul_pow, mul_pow]
      ring
    have hWp2 : (C * W) ^ (k + 1) ≤
        C ^ (k + 1) * 2 ^ (k + 1) * (1 + r ^ 2) ^ (k + 1) := by
      rw [← hp2]
      exact hWp
    have h1 : (C * W) ^ (k + 1) * (1 + Z0) ≤
        (C ^ (k + 1) * 2 ^ (k + 1) * (1 + r ^ 2) ^ (k + 1)) * (1 + r ^ 2) :=
      mul_le_mul hWp2 hZ1 (by linarith) (by positivity)
    calc (C * W) ^ (k + 1) * (1 + Z0)
        ≤ (C ^ (k + 1) * 2 ^ (k + 1) * (1 + r ^ 2) ^ (k + 1)) * (1 + r ^ 2) := h1
      _ = C ^ (k + 1) * 2 ^ (k + 1) * ((1 + r ^ 2) ^ (k + 2)) := by ring
      _ ≤ C ^ (k + 1) * 2 ^ (k + 1) * (1 + r) ^ (2 * (k + 2)) := by
          gcongr
  have hdiv : 1 / (ε / ((C * W) ^ (k + 1) * (1 + Z0))) =
      ((C * W) ^ (k + 1) * (1 + Z0)) / ε := by
    field_simp
  rw [hdiv, div_le_iff₀ hε]
  have hmul : C ^ (k + 1) * 2 ^ (k + 1) / ε * (1 + r) ^ (2 * (k + 2)) * ε =
      C ^ (k + 1) * 2 ^ (k + 1) * (1 + r) ^ (2 * (k + 2)) := by
    field_simp
  rw [hmul]
  exact hnum

private theorem layerCharge_layerLeadPrefix {C : LayerCertificate K S}
    (A : PrimitiveFlagMap (.layer S C) D) (κ : ℕ) :
    layerCharge A (layerLeadPrefix A κ) = κ := by
  unfold layerCharge layerLeadPrefix
  have hpos : 0 < layerLeadCoeff A := layerLeadCoeff_pos A
  rw [dif_pos (Nat.lt_succ_self (layerLeadNode A).val)]
  have harg : (if (⟨(layerLeadNode A).val, Nat.lt_succ_self (layerLeadNode A).val⟩ :
        Fin ((layerLeadNode A).val + 1)).val = (layerLeadNode A).val
      then layerLeadCoeff A * (κ : ℝ) else 0) = layerLeadCoeff A * (κ : ℝ) := by
    rw [if_pos rfl]
  rw [harg]
  rw [mul_div_cancel_left₀ _ hpos.ne']
  exact Nat.floor_natCast κ

private theorem transitionBudget_le_maxTransitionBudget {m n k : ℕ} {b : Space n}
    (W : PacketRequest m n k b) {t : TransitionRequest m} (ht : t ∈ W.transitions) :
    max 0 t.budget ≤ maxTransitionBudget W := by
  unfold maxTransitionBudget
  generalize W.transitions = l at ht ⊢
  induction l with
  | nil => simp at ht
  | cons u l ih =>
      simp only [List.mem_cons] at ht
      simp only [List.foldr]
      rcases ht with rfl | ht
      · exact le_max_left _ _
      · exact le_max_of_le_right (ih ht)

private theorem exists_pow_mul_exp_neg_bound (P : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → (1 + x) ^ P * Real.exp (-(c * x)) ≤ K := by
  classical
  set f : ℝ → ℝ := fun x => (1 + x) ^ P * Real.exp (-(c * x)) with hf
  have hcont : Continuous f := by
    rw [hf]; fun_prop
  have hbase := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (P : ℝ) c hc
  have hupper : Filter.Tendsto
      (fun x : ℝ => (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))))
      Filter.atTop (nhds 0) := by
    simpa using hbase.const_mul ((2 : ℝ) ^ P)
  have htend : Filter.Tendsto f Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [hf]
      exact mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + x) P) (Real.exp_pos _).le
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : (0 : ℝ) ≤ x := by linarith
      have hle : (1 + x) ^ P ≤ (2 * x) ^ P :=
        pow_le_pow_left₀ (by linarith) (by linarith) P
      calc (1 + x) ^ P * Real.exp (-(c * x)) ≤ (2 * x) ^ P * Real.exp (-(c * x)) := by
            gcongr
        _ = (2 : ℝ) ^ P * (x ^ P * Real.exp (-(c * x))) := by rw [mul_pow]; ring
        _ = (2 : ℝ) ^ P * (x ^ (P : ℝ) * Real.exp (-(c * x))) := by rw [Real.rpow_natCast]
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, ∀ x : ℝ, R₀ ≤ x → f x ≤ 1 := by
    have hev : ∀ᶠ x : ℝ in Filter.atTop, f x ∈ Metric.closedBall (0 : ℝ) 1 :=
      htend (Metric.closedBall_mem_nhds (0 : ℝ) (by norm_num))
    obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 hev
    refine ⟨R₀, fun x hx => ?_⟩
    have h := hR₀ x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h
    have := (abs_le.1 h).2
    linarith
  set R := max R₀ 0 with hRdef
  have hRle : ∀ x : ℝ, R ≤ x → f x ≤ 1 := fun x hx => hR₀ x ((le_max_left _ _).trans hx)
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_Icc.exists_isMaxOn
    (show (Set.Icc (0 : ℝ) R).Nonempty from ⟨0, le_refl 0, le_max_right _ _⟩)
    hcont.continuousOn
  refine ⟨max 1 (f x₀), le_trans zero_le_one (le_max_left _ _), fun x hx => ?_⟩
  rcases lt_or_ge x R with h | h
  · exact (hx₀max ⟨hx, le_of_lt h⟩).trans (le_max_right _ _)
  · exact (hRle x h).trans (le_max_left _ _)

private theorem exists_poly_exp_absorb (A₁ A₂ : ℝ) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (P Q : ℕ) {d₁ d₂ d₀ : ℝ} (hd₁ : d₀ < d₁) (hd₂ : d₀ < d₂) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℝ, 0 ≤ r →
      (A₁ * ((1 + r) ^ P * Real.exp (-(d₁ * r))) + A₂ * Real.exp (-(d₂ * r))) *
        (1 + r) ^ Q ≤ K * Real.exp (-(d₀ * r)) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_pow_mul_exp_neg_bound (P + Q) (sub_pos.mpr hd₁)
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_pow_mul_exp_neg_bound Q (sub_pos.mpr hd₂)
  refine ⟨A₁ * K₁ + A₂ * K₂, add_nonneg (mul_nonneg hA₁ hK₁0) (mul_nonneg hA₂ hK₂0),
    fun r hr => ?_⟩
  have hsplit : Real.exp (-(d₁ * r)) = Real.exp (-((d₁ - d₀) * r)) * Real.exp (-(d₀ * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsplit₂ : Real.exp (-(d₂ * r)) = Real.exp (-((d₂ - d₀) * r)) * Real.exp (-(d₀ * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : A₁ * ((1 + r) ^ (P + Q) * Real.exp (-((d₁ - d₀) * r))) ≤ A₁ * K₁ :=
    mul_le_mul_of_nonneg_left (hK₁ r hr) hA₁
  have h2 : A₂ * ((1 + r) ^ Q * Real.exp (-((d₂ - d₀) * r))) ≤ A₂ * K₂ :=
    mul_le_mul_of_nonneg_left (hK₂ r hr) hA₂
  calc (A₁ * ((1 + r) ^ P * Real.exp (-(d₁ * r))) + A₂ * Real.exp (-(d₂ * r))) * (1 + r) ^ Q
      = Real.exp (-(d₀ * r)) * (A₁ * ((1 + r) ^ (P + Q) * Real.exp (-((d₁ - d₀) * r))) +
          A₂ * ((1 + r) ^ Q * Real.exp (-((d₂ - d₀) * r)))) := by
        rw [hsplit, hsplit₂, pow_add]; ring
    _ ≤ Real.exp (-(d₀ * r)) * (A₁ * K₁ + A₂ * K₂) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        linarith
    _ = (A₁ * K₁ + A₂ * K₂) * Real.exp (-(d₀ * r)) := by ring

private theorem lead_poly_exp_bracket (C₀s Cpoly r : ℝ) (Np : ℕ) (Kc : ℕ) (α Kclk ηs c₀s Mgeo : ℝ)
    (hC₀s : 0 ≤ C₀s) (hCp : 0 ≤ Cpoly) (hr : 0 ≤ r) :
    C₀s * ((Cpoly * (1 + r ^ 2)) ^ Np * Real.exp (-((Kc : ℝ) * (α * r - Kclk - ηs))) +
        Real.exp (-(c₀s * (Mgeo * r - ηs)))) ≤
      (C₀s * Cpoly ^ Np * Real.exp ((Kc : ℝ) * (Kclk + ηs))) *
        ((1 + r) ^ (2 * Np) * Real.exp (-((Kc : ℝ) * α * r))) +
      (C₀s * Real.exp (c₀s * ηs)) * Real.exp (-(c₀s * Mgeo * r)) := by
  have h1 : 1 + r ^ 2 ≤ (1 + r) ^ 2 := by
    have : (1 + r) ^ 2 = 1 + r ^ 2 + 2 * r := by ring
    rw [this]
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hr]
  have h2 : (1 + r ^ 2) ^ Np ≤ (1 + r) ^ (2 * Np) := by
    have hpos : (0 : ℝ) ≤ 1 + r ^ 2 := by positivity
    have hpow := pow_le_pow_left₀ hpos h1 Np
    have he : ((1 + r) ^ 2) ^ Np = (1 + r) ^ (2 * Np) := by rw [← pow_mul]
    rwa [he] at hpow
  have hbase : (Cpoly * (1 + r ^ 2)) ^ Np ≤ Cpoly ^ Np * (1 + r) ^ (2 * Np) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hCp Np)
  have he1 : Real.exp (-((Kc : ℝ) * (α * r - Kclk - ηs))) =
      Real.exp ((Kc : ℝ) * (Kclk + ηs)) * Real.exp (-((Kc : ℝ) * α * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-(c₀s * (Mgeo * r - ηs))) =
      Real.exp (c₀s * ηs) * Real.exp (-(c₀s * Mgeo * r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hterm1 : C₀s * ((Cpoly * (1 + r ^ 2)) ^ Np * Real.exp (-((Kc : ℝ) * (α * r - Kclk - ηs)))) ≤
      (C₀s * Cpoly ^ Np * Real.exp ((Kc : ℝ) * (Kclk + ηs))) *
        ((1 + r) ^ (2 * Np) * Real.exp (-((Kc : ℝ) * α * r))) := by
    rw [he1]
    have hstep : (Cpoly * (1 + r ^ 2)) ^ Np * (Real.exp ((Kc : ℝ) * (Kclk + ηs)) * Real.exp (-((Kc : ℝ) * α * r)))
        ≤ (Cpoly ^ Np * (1 + r) ^ (2 * Np)) * (Real.exp ((Kc : ℝ) * (Kclk + ηs)) * Real.exp (-((Kc : ℝ) * α * r))) :=
      mul_le_mul_of_nonneg_right hbase (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hstep hC₀s
    calc C₀s * ((Cpoly * (1 + r ^ 2)) ^ Np * (Real.exp ((Kc : ℝ) * (Kclk + ηs)) * Real.exp (-((Kc : ℝ) * α * r))))
        ≤ C₀s * ((Cpoly ^ Np * (1 + r) ^ (2 * Np)) * (Real.exp ((Kc : ℝ) * (Kclk + ηs)) * Real.exp (-((Kc : ℝ) * α * r)))) := hmul2
      _ = (C₀s * Cpoly ^ Np * Real.exp ((Kc : ℝ) * (Kclk + ηs))) *
          ((1 + r) ^ (2 * Np) * Real.exp (-((Kc : ℝ) * α * r))) := by ring
  have hterm2 : C₀s * Real.exp (-(c₀s * (Mgeo * r - ηs))) =
      (C₀s * Real.exp (c₀s * ηs)) * Real.exp (-(c₀s * Mgeo * r)) := by
    rw [he2]; ring
  calc C₀s * ((Cpoly * (1 + r ^ 2)) ^ Np * Real.exp (-((Kc : ℝ) * (α * r - Kclk - ηs))) +
        Real.exp (-(c₀s * (Mgeo * r - ηs))))
      = C₀s * ((Cpoly * (1 + r ^ 2)) ^ Np * Real.exp (-((Kc : ℝ) * (α * r - Kclk - ηs)))) +
        C₀s * Real.exp (-(c₀s * (Mgeo * r - ηs))) := by ring
    _ ≤ (C₀s * Cpoly ^ Np * Real.exp ((Kc : ℝ) * (Kclk + ηs))) *
          ((1 + r) ^ (2 * Np) * Real.exp (-((Kc : ℝ) * α * r))) +
        (C₀s * Real.exp (c₀s * ηs)) * Real.exp (-(c₀s * Mgeo * r)) := by
      rw [hterm2]
      linarith [hterm1]

private theorem lead_inv_delta_pow_bound (N Nmax m : ℕ) (ρ Cρ r : ℝ)
    (hN : N ≤ Nmax) (hρ : 0 < ρ) (hCρ : 1 ≤ Cρ) (hr : 0 ≤ r)
    (hρC : 1 / ρ ≤ Cρ * (1 + r) ^ (2 * m + 4)) :
    (2 / (ρ / ((N : ℝ) + 1))) ^ N ≤
      (2 * ((Nmax : ℝ) + 1)) ^ Nmax * Cρ ^ Nmax * (1 + r) ^ (Nmax * (2 * m + 4)) := by
  have hN_cast : (N : ℝ) ≤ (Nmax : ℝ) := by exact_mod_cast hN
  have hbase_pos : (0 : ℝ) ≤ 2 * ((N : ℝ) + 1) := by positivity
  have hbase_le : 2 * ((N : ℝ) + 1) ≤ 2 * ((Nmax : ℝ) + 1) := by linarith
  have hbase_ge1 : (1 : ℝ) ≤ 2 * ((Nmax : ℝ) + 1) := by linarith
  have hpow1 : (2 * ((N : ℝ) + 1)) ^ N ≤ (2 * ((Nmax : ℝ) + 1)) ^ Nmax := by
    have h1 := pow_le_pow_left₀ hbase_pos hbase_le N
    have h2 := pow_le_pow_right₀ hbase_ge1 hN
    exact h1.trans h2
  have h1r : (1 : ℝ) ≤ 1 + r := by linarith
  have hmul_le : N * (2 * m + 4) ≤ Nmax * (2 * m + 4) := Nat.mul_le_mul_right _ hN
  have hpow_r : (1 + r) ^ (N * (2 * m + 4)) ≤ (1 + r) ^ (Nmax * (2 * m + 4)) :=
    pow_le_pow_right₀ h1r hmul_le
  have hpow_Cρ : Cρ ^ N ≤ Cρ ^ Nmax := pow_le_pow_right₀ hCρ hN
  have hinv_ρ_pos : (0 : ℝ) ≤ 1 / ρ := by positivity
  have hinv_ρ_pow : (1 / ρ) ^ N ≤ Cρ ^ Nmax * (1 + r) ^ (Nmax * (2 * m + 4)) := by
    have h1 := pow_le_pow_left₀ hinv_ρ_pos hρC N
    have hcomm : (2 * m + 4) * N = N * (2 * m + 4) := Nat.mul_comm _ _
    rw [mul_pow, ← pow_mul, hcomm] at h1
    have h2 : Cρ ^ N * (1 + r) ^ (N * (2 * m + 4)) ≤ Cρ ^ Nmax * (1 + r) ^ (Nmax * (2 * m + 4)) :=
      mul_le_mul hpow_Cρ hpow_r (by positivity) (by positivity)
    exact h1.trans h2
  have hdiv : 2 / (ρ / ((N : ℝ) + 1)) = (2 * ((N : ℝ) + 1)) * (1 / ρ) := by
    field_simp
  rw [hdiv, mul_pow]
  have hres := mul_le_mul hpow1 hinv_ρ_pow (by positivity) (by positivity)
  calc (2 * ((N : ℝ) + 1)) ^ N * (1 / ρ) ^ N
      ≤ (2 * ((Nmax : ℝ) + 1)) ^ Nmax * (Cρ ^ Nmax * (1 + r) ^ (Nmax * (2 * m + 4))) := hres
    _ = (2 * ((Nmax : ℝ) + 1)) ^ Nmax * Cρ ^ Nmax * (1 + r) ^ (Nmax * (2 * m + 4)) := by ring

/-- Jet bounds of the transition remainder of a re-evaluated layer jet at a
present label of the leading band `i`, at the test inputs of the fringe: the
actual output against the charge description to a large fixed charge, whose
children `κ A₀` carry the weighted inverse-clock series
`∑_d ψ (p_κ |q₀| - d) c(κ, ℓ, d) q^{ℓ-d}` exactly (`q = A₀ Z_i (1 + Θ)`). The soft
weights differ from a sharp order `J ∈ [p'|q|/2, p'|q|]` of `X.remainder` (any
`p' ≤ p₀`) by a doubly exponentially small amount below it and by the Gevrey
tail above it, both `O(exp (-c |q|))`; the charge remainder `|q|^C |e^{-q}|^{K+1}` and
the optimal error `exp (-c |q|)` pay every fixed depth on the `i` fringe, where
`Re q ≥ c Re Z_i` and `Re Z_i / |Z_i| → 0`. Independent derivatives: the derived
description of the word (`layerJetCoefficient`), and the diagonal restriction
of a holomorphic function on small bidisks for the real-analytic weights.
Source: `07-regular.tex:449–457,535–557`. -/
theorem layer_leadTransition_jets (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (hC : B.Compatible C) (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a))
    (R' : PacketRequest m n k b) {ι : Type}
    (T : ControlledPacketTests F b (layerRequestPlan X C hC A word R').working ι)
    (seed E' : ∀ i, PacketEvaluation (layerCore X C hC A word) (T.test i))
    (hT : T.Covers (layerRequestPlan X C hC A word R').comparisons)
    (hE : ∀ i, ChartReevaluation (layerJet X C hC A word) (layerMap_nodes_pos A) (T.test i)
      (seed i) (E' i))
    (t : TransitionRequest m) (ht : t ∈ (layerRequestPlan X C hC A word R').working.transitions)
    (hpres : ¬ labelAbsent (layerTree X C A word) t.sign ⟨t.band.castSucc, t.prefixValues⟩)
    (hj : t.band = layerLeadNode A) :
    EventuallyInThreshold T fun K H => ∀ i word', word' ∈ (layerRequestPlan X C hC A word R').working.derivatives →
      ∀ z, z ∈ ((T.test i).geometry.room t.sign t.band).fringe → H.Ready (T.test i).path z.re →
        ‖complexIndependentJet word'
            (layerTransitionFun X C A word t ((layerRequestPlan X C hC A word R').truncation t ht).terms)
            ((T.test i).input z)‖ ≤
          K * Real.exp (-t.budget * (((T.test i).geometry.determination t.sign t.band).scale t.band z).re) := by
  classical
  -- leading band and its inverse index
  obtain ⟨hleadsig, hσm⟩ := layerInverseIndex_bounds A
  have hleadsucc : (layerLeadNode A).val + 1 ≤ layerInverseIndex A := hleadsig
  -- the transition value at the leading band
  obtain ⟨Kc, hlt, hKc1, hKc2, htrans⟩ :=
    layerTransitionFun_lead X C hC A word R' t ht hpres hj
  have hA₀ : 0 < layerLeadCoeff A := layerLeadCoeff_pos A
  have hKcpos : 0 < Kc := by
    have h1 : (0 : ℝ) < max 0 t.budget + 1 := by positivity
    have h2 : (0 : ℝ) < (Kc : ℝ) := by nlinarith
    exact_mod_cast h2
  -- the common budget of the plan
  set Bm := maxTransitionBudget
    (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working with hBm
  have htW : t ∈ (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working.transitions :=
    ht
  have hbudget : t.budget ≤ Bm := by
    have h := transitionBudget_le_maxTransitionBudget _ htW
    have h0 : t.budget ≤ max 0 t.budget := le_max_right _ _
    rw [hBm]
    linarith
  have hBm0 : 0 ≤ Bm := maxTransitionBudget_nonneg _
  -- the box margin and the soft charge bound
  have hmargin : 0 < layerBoxMargin B A := layerBoxMargin_pos hC
  set μ := layerBoxMargin B A / 2 with hμ
  have hμpos : 0 < μ := half_pos hmargin
  obtain ⟨thr, sl, C₀s, c₀s, hc₀s, hC₀s, hsoft⟩ := layer_lead_soft_bound X C word hμpos Kc
  -- the clock sector with fixed margins, and the scale thresholds
  set Cc := ∑ l : Fin m, |clockCoefficients (A.clockExpression 0) l| with hCc
  set thr' := max (max (thr + 1) (max 1 (Φ.sectorThreshold + 1)))
    (max (2 * |sl| * Real.log 2 + 2) (2 * (max Φ.sectorSlope 0) * Real.log 2 + 2)) with hthr'
  set sl' := max (max (2 * max sl 0 + 1) (2 * max Φ.sectorSlope 0 + 1)) 1 with hsl'
  -- the clock remainder bound on the restricted chart and the polynomial clock constant
  have hball4 : Metric.ball (complexify b) (2 * (2 * layerChartRadius A)) ⊆
      (layerBaseChartData A).ordinaryDomain := by
    rw [show 2 * (2 * layerChartRadius A) = 4 * layerChartRadius A by ring]
    exact ball_layerChartRadius A
  obtain ⟨Ko, hKo⟩ := LayerChartData.exists_restrict_clock_bound (layerBaseChartData A)
    (ρ := 2 * layerChartRadius A) (by have h := layerChartRadius_pos A; linarith) hball4
  -- the doubled chart (uniform ordinary margin) and the polynomial clock-correction motion
  have h2ρc : 0 < 2 * layerChartRadius A := by
    have := layerChartRadius_pos A; linarith
  let Y2 : LayerChartData A ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρc) :=
    (layerBaseChartData A).restrict (2 * layerChartRadius A) h2ρc
  obtain ⟨κ₁, hκ₁pos, hκ₁motion⟩ :=
    layerTheta_pointAt_motion_poly X C word Y2 ((layerLeadNode A).val + 1) (Ko + 1)
  set Mgeo := max 16 (max (max ((Bm + 1) / c₀s + 1) (max ((2 * (Cc + 1)) / layerLeadCoeff A) 4))
    ((32 * (Cc + Ko + 1)) / layerLeadCoeff A + 4)) with hMgeo
  set Cq := max 1 (Cc + Ko + 1) with hCq
  have hCq1 : 1 ≤ Cq := le_max_left _ _
  set Nmax := ((layerRequestPlan X C hC A word R').working.derivatives).sup List.length with hNmax
  have hne : (Finset.range Kc).Nonempty := ⟨0, Finset.mem_range.mpr hKcpos⟩
  set Pmax : ℝ := Finset.sup' (Finset.range Kc) hne (fun κ => layerProportion X C word κ) with hPmax
  set Np := Nat.ceil C₀s with hNp
  have hNp_ge : C₀s ≤ (Np : ℝ) := Nat.le_ceil C₀s
  obtain ⟨Kclk, Hclk, hHclk, hclk⟩ :=
    layer_leadFringe_clock X C hC A word R' T hT seed thr' sl' Mgeo
  obtain ⟨Hsc, hHsc, hsc⟩ :=
    layer_leadFringe_scales X C hC A word R' T hT seed t ht hpres hj
  -- an error threshold and a fixed gap comparison
  obtain ⟨Uerr, hUerr⟩ : ∃ U, ∀ u ≥ U, T.geometry_error.value u ≤ 1 / 8 := by
    have h := T.geometry_error.tends_zero (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
    obtain ⟨U, hU⟩ := Filter.mem_atTop_sets.mp h
    exact ⟨U, fun u hu => hU u hu⟩
  have hm_pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) (layerLeadNode A).isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  set g₀ : ℝ := Real.log (48 * (Cc + 1) / layerLeadCoeff A * Real.exp (1 / 4) + 1) with hg₀
  -- the combined numerical threshold
  set H₀ : RateThreshold m :=
    ⟨Hclk.comparisons ++ (Hsc.comparisons ++ (allGapComparisons m g₀ ++
      [(.logarithm last, Real.exp Uerr)]))⟩ with hH₀def
  have hH₀ : ∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rw [hH₀def] at he
    simp only [List.mem_append, List.mem_singleton] at he
    rcases he with he | he | he | he
    · exact hHclk e he
    · exact hHsc e he
    · obtain ⟨a, b, hab, rfl⟩ := mem_allGapComparisons.mp he
      obtain ⟨t, ht, hte⟩ := T.gap_comparisons a b hab
      exact ⟨t, ht, hte.symm⟩
    · obtain ⟨t, ht, hte⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, by rw [he]; exact hte.symm⟩
  have hlt' : (layerLeadNode A).val + 1 < m := lt_of_le_of_lt hleadsucc hσm
  have hbid := fun κ : ℕ => layerPrefixWeighted_bidisk X C word A
      ⟨(layerLeadNode A).val + 1, hlt'⟩ (layerLeadPrefix A κ)
      (Nat.lt_succ_self _) hleadsucc (η := 1) (by norm_num)
  choose C₀κ ε₀κ Mκ cκ hbidκ using hbid

  -- the fixed clock-motion and point-motion tolerances
  set sPlus := max sl 0 with hsPlus
  set sΦ := max Φ.sectorSlope 0 with hsΦ
  set ηs := min (1 / 2) (min (1 / (2 * (sPlus + 1))) (1 / (2 * (sΦ + 1)))) with hηs
  have hηs_pos : 0 < ηs := by
    rw [hηs]
    exact lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hηs_half : ηs ≤ 1 / 2 := min_le_left _ _
  have hCc0 : 0 ≤ Cc := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hCc1 : 0 < Cc + 1 := by positivity
  have hPmax_pos : 0 < Pmax := by
    have hmem : 0 ∈ Finset.range Kc := Finset.mem_range.mpr hKcpos
    have h1 : layerProportion X C word 0 ≤ Pmax :=
      Finset.le_sup' (f := fun κ => layerProportion X C word κ) hmem
    exact lt_of_lt_of_le (layerProportion_pos X C word 0).1 h1
  have hPden_pos : 0 < 12 * (Pmax * layerLeadCoeff A + 1) := by positivity
  set εmot := min (min (1 / 2) (min (min (ηs / (Cc + 1)) (μ / 2))
      (Real.pi / (12 * (Pmax * layerLeadCoeff A + 1))))) (1 / (16 * κ₁)) with hεmot
  have hεmot_pos : 0 < εmot := by
    rw [hεmot]
    refine lt_min ?_ (div_pos one_pos (mul_pos (by norm_num) hκ₁pos))
    refine lt_min (by norm_num) ?_
    exact lt_min (lt_min (div_pos hηs_pos hCc1) (half_pos hμpos))
      (div_pos Real.pi_pos hPden_pos)
  have hεmot_half : εmot ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hεmot_η : εmot ≤ ηs / (Cc + 1) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hεmot_μ : εmot ≤ μ / 2 :=
    (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hεmot_π : εmot ≤ Real.pi / (12 * (Pmax * layerLeadCoeff A + 1)) :=
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεmot_θ : εmot ≤ 1 / (16 * κ₁) := min_le_right _ _
  have hεmot_κ : εmot * κ₁ ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hεmot_θ hκ₁pos.le
    have h16 : (1 / (16 * κ₁)) * κ₁ = 1 / 16 := by
      field_simp
    rw [h16] at h
    linarith
  have hclock_mot : (Cc + 1) * εmot ≤ ηs := by
    have h := mul_le_mul_of_nonneg_left hεmot_η hCc1.le
    rwa [mul_div_cancel₀ _ hCc1.ne'] at h
  obtain ⟨C₀m, hC₀m1, hmot⟩ := layerLatePoint_motion A
  -- the final numerical constants (independent of the test point)
  set α : ℝ := layerLeadCoeff A * (1 - 1 / (4 * (1 + Bm))) with hα
  set Cpoly : ℝ := max 1 ((25 / 16) * layerLeadCoeff A) with hCpoly
  have hCpoly1 : 1 ≤ Cpoly := le_max_left _ _
  have hCpA : (25 / 16) * layerLeadCoeff A ≤ Cpoly := le_max_right _ _
  set Cb : ℝ := 1 + Finset.sup' (Finset.range Kc) hne (fun κ => (C₀κ κ) ^ (m + 1) * 2 ^ (m + 1) / ε₀κ κ) with hCb
  have hCb_ge : ∀ κ ∈ Finset.range Kc,
      (C₀κ κ) ^ (m + 1) * 2 ^ (m + 1) / ε₀κ κ ≤ Cb := by
    intro κ hκ
    have h := Finset.le_sup' (f := fun κ => (C₀κ κ) ^ (m + 1) * 2 ^ (m + 1) / ε₀κ κ) hκ
    rw [hCb]; linarith
  set Cm : ℝ := (C₀m) ^ (m + 1) * 2 ^ (m + 1) / εmot + 1 with hCm
  set Cρ : ℝ := Cb + Cm + 1 with hCρ
  have hBm1 : (0 : ℝ) < 1 + Bm := by linarith
  have hαfac_lo : 1 / 2 ≤ 1 - 1 / (4 * (1 + Bm)) := by
    have h : 1 / (4 * (1 + Bm)) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + Bm))]
      nlinarith [hBm0]
    linarith
  have hαfac_le : 1 - 1 / (4 * (1 + Bm)) ≤ 1 := by
    have : 0 ≤ 1 / (4 * (1 + Bm)) := by positivity
    linarith
  have hαfac_pos : (0 : ℝ) < 1 - 1 / (4 * (1 + Bm)) := by linarith
  have hd₁ : t.budget < Kc * α := by
    have hAK : max 0 t.budget + 1 ≤ layerLeadCoeff A * (Kc : ℝ) := hKc2
    have hbud : t.budget ≤ max 0 t.budget := le_max_right _ _
    by_cases hsign : 0 ≤ t.budget + 1
    · have hmul := mul_le_mul_of_nonneg_right hAK (by linarith : (0 : ℝ) ≤ 1 - 1 / (4 * (1 + Bm)))
      have hfrac : (t.budget + 1) / (4 * (1 + Bm)) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + Bm))]
        nlinarith
      have hval : (t.budget + 1) * (1 - 1 / (4 * (1 + Bm))) =
          (t.budget + 1) - (t.budget + 1) / (4 * (1 + Bm)) := by
        field_simp
      rw [hα]
      nlinarith [hmul, hfrac, hval]
    · push_neg at hsign
      have hmax0 : max 0 t.budget = 0 := max_eq_left (by linarith)
      have hAK1 : 1 ≤ layerLeadCoeff A * (Kc : ℝ) := by simpa [hmax0] using hAK
      have hmul := mul_le_mul_of_nonneg_right hAK1
        (by linarith : (0 : ℝ) ≤ 1 - 1 / (4 * (1 + Bm)))
      rw [hα]
      nlinarith [hmul, hαfac_lo, hsign]
  have hd₂ : t.budget < c₀s * Mgeo := by
    have hMge : (Bm + 1) / c₀s + 1 ≤ Mgeo := by
      rw [hMgeo]
      exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
    have h1 : Bm + 1 ≤ c₀s * Mgeo := by
      have := mul_le_mul_of_nonneg_left hMge hc₀s.le
      have he : c₀s * ((Bm + 1) / c₀s + 1) = (Bm + 1) + c₀s := by field_simp
      rw [he] at this
      linarith
    linarith [hbudget]
  set A₁ : ℝ := C₀s * Cpoly ^ Np * Real.exp (Kc * (Kclk + ηs)) with hA₁
  set A₂ : ℝ := C₀s * Real.exp (c₀s * ηs) with hA₂
  have hA1 : 0 ≤ A₁ := by
    rw [hA₁]
    exact mul_nonneg (mul_nonneg hC₀s (pow_nonneg (by linarith) _)) (Real.exp_pos _).le
  have hA2 : 0 ≤ A₂ := by
    rw [hA₂]
    exact mul_nonneg hC₀s (Real.exp_pos _).le
  obtain ⟨Kabs, hKabs0, hKabs⟩ := exists_poly_exp_absorb A₁ A₂ hA1 hA2
    (2 * Np) (Nmax * (2 * m + 4))
    (d₀ := t.budget) (d₁ := Kc * α) (d₂ := c₀s * Mgeo) hd₁ hd₂
  set K0final : ℝ := ((2 * ((Nmax : ℝ) + 1)) ^ Nmax) * Cρ ^ Nmax * Kabs with hK0
  refine ⟨K0final, H₀, hH₀, ?_⟩

  intro K H hK hH i' word' hword z hz hready
  -- readiness against the two fringe thresholds
  have hrclk : Hclk.Ready (T.test i').path z.re :=
    fun e he => hready e (hH e (by rw [hH₀def]; exact List.mem_append_left _ he))
  have hrsc : Hsc.Ready (T.test i').path z.re :=
    fun e he => hready e (hH e (by
      rw [hH₀def]; exact List.mem_append_right _ (List.mem_append_left _ he)))
  -- the gap and error comparisons of the combined threshold
  have hready_gap : ∀ a b : Fin m, a < b →
      g₀ ≤ (T.test i').path.referenceLog a z.re - (T.test i').path.referenceLog b z.re := by
    intro a b hab
    have hmem : (gapExpression a b, g₀) ∈ H₀.comparisons := by
      rw [hH₀def]
      exact List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_left _
          (mem_allGapComparisons.mpr ⟨a, b, hab, rfl⟩)))
    have h := hready (gapExpression a b, g₀) (hH _ hmem)
    have h' : g₀ + (T.test i').path.referenceLog b z.re ≤
        (T.test i').path.referenceLog a z.re := by
      simpa [gapExpression, RateExpression.eval] using h
    linarith
  have hready_err : T.geometry_error.value z.re ≤ 1 / 8 := by
    have hmem : ((.logarithm last : RateExpression m), Real.exp Uerr) ∈ H₀.comparisons := by
      rw [hH₀def]
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
    have h := hready (.logarithm last, Real.exp Uerr) (hH _ hmem)
    have hlast : (T.test i').path.smallestNode = last := by
      apply Fin.ext
      have hh := (T.test i').path.smallest_last
      simp only [last]
      omega
    have hstart : (T.test i').path.start < z.re := by
      have h1 : (T.test i').path.start ≤ ((T.test i').geometry.room t.sign (layerLeadNode A)).start := by
        rw [(T.test i').geometry.common_start]
        exact (T.test i').geometry.path_start
      exact lt_of_le_of_lt h1 (hj ▸ hz).1.1
    have h2 : Real.exp Uerr ≤ (T.test i').path.referenceLog (T.test i').path.smallestNode z.re := by
      simpa [RateExpression.eval, hlast] using h
    rw [(T.test i').path.smallest_log z.re hstart, Real.exp_le_exp] at h2
    exact hUerr z.re h2
  -- the fringe clock facts, restated at the transition's band
  obtain ⟨hqsec, hqre, hqnorm, hrge⟩ :=
    hj.symm ▸ (hclk i' t.sign z (hj ▸ hz) hrclk)
  -- the fringe scale facts at the transition's band
  obtain ⟨hscale_eq, hscale_norm, hscale_later, hlate, hprefixdom⟩ := hsc i' z hz hrsc
  -- the test input and the leading scale's real part
  set x₀ : ComplexSpace (n + k) := (T.test i').input z with hx₀
  set r : ℝ := (((T.test i').geometry.determination t.sign t.band).scale t.band z).re with hr
  -- normalise the transition band to the leading node in the fringe facts
  rw [hj] at hz hscale_eq hr
  -- the leading scale and the bound on the real parts of all later scales
  set Z0 : ℝ := ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ with hZ0
  set W : ℝ := Z0 + 2 with hW
  have hW1 : 1 ≤ W := by
    rw [hW]
    linarith [norm_nonneg (flagScales (layerChartExtension A) x₀ (layerLeadNode A))]
  have hr_nonneg : 0 ≤ r := by
    have h1 : (1 : ℝ) ≤ Mgeo := le_trans (by norm_num) (le_max_left _ _)
    linarith
  have hrZ0 : r ≤ Z0 := by
    rw [hr, hZ0]
    calc (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale (layerLeadNode A) z).re
        ≤ ‖(((T.test i').geometry.determination t.sign (layerLeadNode A)).scale (layerLeadNode A) z)‖ :=
          Complex.re_le_norm _
      _ = ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ := by rw [hscale_eq]
  have hZ0pos : 0 < Z0 := by
    have h1 : (1 : ℝ) ≤ Mgeo := le_trans (by norm_num) (le_max_left _ _)
    linarith [hrge]
  -- later scales have nonnegative real parts and real parts at most the leading one
  have hret : ∀ l : Fin m, layerLeadNode A < l →
      0 < (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale l z).re := by
    intro l hl
    have hdom : z ∈ ((T.test i').geometry.room t.sign (layerLeadNode A)).domain := hz.1
    have hstart : ((T.test i').geometry.room t.sign (layerLeadNode A)).start < z.re := hdom.1
    have hlog : (1 : ℝ) < (T.test i').path.referenceLog l z.re :=
      (T.test i').geometry.reference_positive t.sign (layerLeadNode A) l z.re hstart
    have hpos : 0 < (T.test i').path.scale l z.re := Real.exp_pos _
    have hden : 0 < (1 + (T.test i').path.referenceLog l z.re) ^ (T.test i').geometry.bufferPower :=
      pow_pos (by linarith) _
    have hbuf := (T.test i').geometry.retained_buffer t.sign (layerLeadNode A) l z (le_of_lt hl) hdom
    exact lt_of_lt_of_le (div_pos hpos hden) hbuf
  have hside := (T.test i').geometry.side_buffer t.sign (layerLeadNode A) z hz
  have hterm_nonneg : ∀ l ∈ Finset.univ.filter (fun k : Fin m => layerLeadNode A < k),
      0 ≤ (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale l z).re :=
    fun l hl => (hret l (Finset.mem_filter.mp hl).2).le
  have hre_le : ∀ l : Fin m, layerLeadNode A < l →
      (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale l z).re ≤ r := by
    intro l hl
    have hmem : l ∈ Finset.univ.filter (fun k : Fin m => layerLeadNode A < k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩
    have hsum : (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale l z).re ≤
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => layerLeadNode A < k),
          (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale k z).re :=
      Finset.single_le_sum (fun k hk => hterm_nonneg k hk) hmem
    have hsw2 : 2 ≤ (T.test i').geometry.sideWeight := (T.test i').geometry.sideWeight_large
    have hSWpos : 0 < (T.test i').geometry.sideWeight := (T.test i').geometry.sideWeight_positive
    have hstart : ((T.test i').geometry.room t.sign (layerLeadNode A)).start < z.re := hz.1.1
    have hlog : (1 : ℝ) < (T.test i').path.referenceLog (layerLeadNode A) z.re :=
      (T.test i').geometry.reference_positive t.sign (layerLeadNode A) (layerLeadNode A) z.re hstart
    have hnonneg : 0 ≤ (T.test i').path.scale (layerLeadNode A) z.re /
        ((T.test i').geometry.constant *
          Real.rpow ((T.test i').path.referenceLog (layerLeadNode A) z.re)
            ((T.test i').geometry.sidePower + 1)) :=
      div_nonneg (Real.exp_pos _).le
        (mul_pos (T.test i').geometry.constant_positive
          (Real.rpow_pos_of_pos (by linarith) _)).le
    have h1 : (T.test i').geometry.sideWeight *
        (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale l z).re ≤
        (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale (layerLeadNode A) z).re := by
      have h2 := mul_le_mul_of_nonneg_left hsum hSWpos.le
      linarith
    have h3 : 2 * (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale l z).re ≤
        (T.test i').geometry.sideWeight *
          (((T.test i').geometry.determination t.sign (layerLeadNode A)).scale l z).re :=
      mul_le_mul_of_nonneg_right hsw2 (hret l hl).le
    rw [hr]
    linarith
  -- the bidisk data of the weighted prefix at the first band after the leading node
  -- the per-charge bidisk radii and their common lower bound
  set ρfun : ℕ → ℝ := fun κ => ε₀κ κ / ((C₀κ κ * W) ^ (m + 1) * (1 + Z0)) with hρfun
  have hρfun_pos : ∀ κ : ℕ, 0 < ρfun κ := by
    intro κ
    have hC0 : 1 ≤ C₀κ κ := (hbidκ κ).1
    have hε0 : 0 < ε₀κ κ := (hbidκ κ).2.1
    exact div_pos hε0 (mul_pos (pow_pos (mul_pos (by linarith) (by linarith)) _) (by linarith))
  set ρb : ℝ := Finset.inf' (Finset.range Kc) hne ρfun with hρb
  have hρb_le : ∀ κ ∈ Finset.range Kc, ρb ≤ ρfun κ := by
    intro κ hκ
    rw [hρb]
    exact Finset.inf'_le (f := ρfun) hκ
  have hρb_pos : 0 < ρb := by
    rw [hρb]
    exact (Finset.lt_inf'_iff hne).mpr (fun κ _ => hρfun_pos κ)
  -- the hypotheses of the bidisk estimate at the test input
  have hWscale : ∀ l : Fin m, (⟨(layerLeadNode A).val + 1, hlt'⟩ : Fin m) ≤ l →
      ‖flagScales (layerChartExtension A) x₀ l‖ ≤ W := by
    intro l hl
    have hval : (layerLeadNode A).val + 1 ≤ l.val := Fin.le_iff_val_le_val.mp hl
    have hile : layerLeadNode A ≤ l := Fin.le_iff_val_le_val.mpr (Nat.le_of_succ_le hval)
    have h := hscale_later l hile
    rw [hW]; linarith
  have hsscale : ∀ l : Fin m, (⟨(layerLeadNode A).val + 1, hlt'⟩ : Fin m) ≤ l →
      |(flagScales (layerChartExtension A) x₀ l).re| ≤ r := by
    intro l hl
    have hval : (layerLeadNode A).val + 1 ≤ l.val := Fin.le_iff_val_le_val.mp hl
    have hilt : layerLeadNode A < l := Fin.lt_iff_val_lt_val.mpr (Nat.lt_of_succ_le hval)
    rw [hscale_eq l, abs_of_pos (hret l hilt)]
    exact hre_le l hilt
  have hηscale : 1 ≤ ‖flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ := by
    have h1 : (1 : ℝ) ≤ Mgeo := le_trans (by norm_num) (le_max_left _ _)
    linarith [hrZ0]
  have hlateW : ∀ u : Fin (layerPresentation X C word (layerChartData A) 0 0).count,
      ¬ (layerPresentation X C word (layerChartData A) 0 0).Early ((layerLeadNode A).val + 1) u →
        ‖((layerPresentation X C word (layerChartData A) 0 0).pointAt ((layerLeadNode A).val + 1) x₀).1 u‖ ≤ W := by
    intro u hu
    have h := hlate u hu
    linarith
  -- the analyticity and diagonal identity of every polarised prefix
  have hbidfacts : ∀ κ : ℕ, κ < Kc →
      AnalyticOnNhd ℂ (layerPolarizedPrefix X C word A ((layerLeadNode A).val + 1) hlt
          (layerLeadPrefix A κ)) (Metric.ball (x₀, star x₀) (ρfun κ)) ∧
      (∀ x ∈ Metric.ball x₀ (ρfun κ),
        layerPrefixValue X C word (layerChartData A) ((layerLeadNode A).val + 1) hlt
          (layerLeadPrefix A κ) x =
        layerPolarizedPrefix X C word A ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) (x, star x)) := by
    intro κ hκ
    obtain ⟨hC0, hε0, hM0, hc0, hmain⟩ := hbidκ κ
    obtain ⟨hana, hdiag, -⟩ := hmain W r hW1 hr_nonneg x₀ hprefixdom hWscale hsscale hηscale hlateW
    exact ⟨hana, hdiag⟩
  -- the extraction domain is open at the test input
  set P0 := layerPresentation X C word (layerChartData A) 0 0 with hP0
  have hEDopen : IsOpen (P0.extractDomain ((layerLeadNode A).val + 1)) := P0.isOpen_extractDomain _
  obtain ⟨rED, hrEDpos, hrEDball⟩ := Metric.isOpen_iff.mp hEDopen x₀ hprefixdom.1
  set ρm : ℝ := εmot / (C₀m * W) ^ (m + 1) with hρm
  have hρm_pos : 0 < ρm := by
    rw [hρm]
    exact div_pos hεmot_pos (pow_pos (mul_pos (by linarith) (by linarith)) _)
  set ρ : ℝ := min (min ρb ρm) 1 with hρ
  have hρ_pos : 0 < ρ := lt_min (lt_min hρb_pos hρm_pos) one_pos
  have hρ_le_ρb : ρ ≤ ρb := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_le_ρfun : ∀ κ : ℕ, κ < Kc → ρ ≤ ρfun κ :=
    fun κ hκ => hρ_le_ρb.trans (hρb_le κ (Finset.mem_range.mpr hκ))
  have hρ_le_ρm : ρ ≤ ρm := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_le_one : ρ ≤ 1 := min_le_right _ _
  -- the test input lies in the chart's ordinary ball, with all later scales at most W
  have hx₀ord : complexOrdinaryPart x₀ ∈ Metric.ball (complexify b) (layerChartRadius A) :=
    FlagChartExtension.restrict_domain (layerBaseExtension D) (layerChartRadius A)
      (layerChartRadius_pos A) hprefixdom.1.1.1.1
  have hWscales_i : ∀ l : Fin m, layerLeadNode A ≤ l →
      ‖flagScales (layerBaseExtension D) x₀ l‖ ≤ W := by
    intro l hl
    have h : ‖flagScales (layerBaseExtension D) x₀ l‖ ≤ Z0 + 1 := hscale_later l hl
    rw [hW]; linarith
  -- the clock coefficients are the leading primary's coefficients
  have hcoeff : clockCoefficients (A.clockExpression 0) = (layerPrimary A).coefficient := by
    have hspec := (layer_clock_primary A).choose_spec
    rw [hspec]
    rfl
  have hczero : ∀ l : Fin m, l < layerLeadNode A → clockCoefficients (A.clockExpression 0) l = 0 := by
    intro l hl
    rw [hcoeff]
    exact (layerPrimary A).positive_leading.choose_spec.2 l hl
  -- motion of the chart data on the polarisation ball
  have hmotion_ball : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain ∧
      complexOrdinaryPart x ∈ Metric.ball (complexify b) (2 * layerChartRadius A) ∧
      ‖layerBoundedPointAt (layerBaseChartData A) (complexOrdinaryPart x) -
        layerBoundedPointAt (layerBaseChartData A) (complexOrdinaryPart x₀)‖ ≤ εmot ∧
      ‖(layerBaseChartData A).clock.value (complexOrdinaryPart x) -
        (layerBaseChartData A).clock.value (complexOrdinaryPart x₀)‖ ≤ εmot ∧
      (∀ l : Fin m, layerLeadNode A ≤ l →
        ‖flagScales (layerBaseExtension D) x l - flagScales (layerBaseExtension D) x₀ l‖ ≤ εmot) ∧
      (∀ t, ‖layerFactor (layerBaseChartData A) t (complexOrdinaryPart x) -
        layerFactor (layerBaseChartData A) t (complexOrdinaryPart x₀)‖ ≤ εmot) := by
    intro x hx
    have hρm' : ‖x - x₀‖ < εmot / (C₀m * W) ^ (m + 1) := lt_of_lt_of_le hx hρ_le_ρm
    obtain ⟨h1, h2, h3, -, h4, h5, h6⟩ :=
      hmot (layerLeadNode A) W εmot hW1 hεmot_pos (by linarith [hεmot_half]) x₀ x hx₀ord hWscales_i hρm'
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  -- the clock motion on the polarisation ball
  have hclock_motion : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x -
        flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x₀‖
        ≤ (Cc + 1) * εmot := by
    intro x hx
    obtain ⟨-, -, -, hclk, hsc, -⟩ := hmotion_ball x hx
    have hsplit : flagComplexClock (layerChartExtension A) (A.clockExpression 0)
          (layerChartData A).clock x -
        flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x₀ =
        (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
            (flagScales (layerChartExtension A) x l - flagScales (layerChartExtension A) x₀ l)) +
          ((layerChartData A).clock.value (complexOrdinaryPart x) -
            (layerChartData A).clock.value (complexOrdinaryPart x₀)) := by
      unfold flagComplexClock
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    have hsum : ‖∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
          (flagScales (layerChartExtension A) x l - flagScales (layerChartExtension A) x₀ l)‖ ≤
        ∑ l : Fin m, |clockCoefficients (A.clockExpression 0) l| * εmot := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => ?_))
      rcases lt_or_ge l (layerLeadNode A) with hl | hl
      · rw [hczero l hl]
        simp
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have h := hsc l hl
        have h' : ‖flagScales (layerChartExtension A) x l - flagScales (layerChartExtension A) x₀ l‖ ≤ εmot := h
        exact mul_le_mul_of_nonneg_left h' (abs_nonneg _)
    have htri := norm_add_le
      (∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
        (flagScales (layerChartExtension A) x l - flagScales (layerChartExtension A) x₀ l))
      ((layerChartData A).clock.value (complexOrdinaryPart x) -
        (layerChartData A).clock.value (complexOrdinaryPart x₀))
    refine htri.trans ?_
    calc ‖∑ l : Fin m, (clockCoefficients (A.clockExpression 0) l : ℂ) *
            (flagScales (layerChartExtension A) x l - flagScales (layerChartExtension A) x₀ l)‖ +
          ‖(layerChartData A).clock.value (complexOrdinaryPart x) -
            (layerChartData A).clock.value (complexOrdinaryPart x₀)‖
        ≤ (∑ l : Fin m, |clockCoefficients (A.clockExpression 0) l| * εmot) + εmot :=
          add_le_add hsum hclk
      _ = Cc * εmot + εmot := by
          rw [← Finset.sum_mul, ← hCc]
      _ = (Cc + 1) * εmot := by ring
  -- the margins of the fixed sectors
  have hthr1' : thr + 1 ≤ thr' := by
    rw [hthr']; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hthrPhi' : Φ.sectorThreshold + 1 ≤ thr' := by
    rw [hthr']
    exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hthr2' : 2 ≤ thr' := by
    rw [hthr']
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsΦ0 : 0 ≤ max Φ.sectorSlope 0 := le_max_right _ _
    have hC : (2 : ℝ) ≤ 2 * (max Φ.sectorSlope 0) * Real.log 2 + 2 := by
      have h0 : 0 ≤ 2 * (max Φ.sectorSlope 0) * Real.log 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) hlog2.le
      linarith
    exact hC.trans (le_trans (le_max_right _ _) (le_max_right _ _))
  have hthrSl' : 2 * |sl| * Real.log 2 + 2 ≤ thr' := by
    rw [hthr']; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hthrSΦ' : 2 * max Φ.sectorSlope 0 * Real.log 2 + 2 ≤ thr' := by
    rw [hthr']; exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hslmargin : 2 * sl + 1 ≤ sl' ∨ sl ≤ 0 := by
    by_cases hs : 0 < sl
    · left
      rw [hsl']
      have heq : 2 * sl + 1 = 2 * max sl 0 + 1 := by rw [max_eq_left hs.le]
      rw [heq]
      exact le_trans (le_max_left _ _) (le_max_left _ _)
    · right; exact le_of_not_gt hs
  have hslPhimargin : 2 * max Φ.sectorSlope 0 + 1 ≤ sl' := by
    rw [hsl']; exact le_trans (le_max_right _ _) (le_max_left _ _)
  -- the clock at every point of the ball lies in both required sectors
  have hsector_pts : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x ∈
        clockSector thr sl ∧
      flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x ∈
        clockSector Φ.sectorThreshold Φ.sectorSlope := by
    intro x hx
    refine lead_sector_membership
      (Q0 := flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x₀)
      (qp := flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x)
      hthr1' hthrPhi' hthr2' hthrSl' hthrSΦ' hslmargin hslPhimargin hηs_half hηs_pos.le
      hqsec.1 hqsec.2 (le_trans (hclock_motion x hx) hclock_mot)
  -- the test input's ordinary part is the ordinary test value
  have hx₀ord_eq : complexOrdinaryPart x₀ = (T.test i').ordinary.value z := by
    funext j
    simp [hx₀, PacketTest.input, complexOrdinaryPart]
  -- the bounded point at the test input lies in the shrunk box room
  have hplan : (T.test i').ordinary.value z ∈
      (layerRequestPlan X C hC A word R').working.ordinary.larger :=
    ((T.test i').room_ordinary_range (hj.symm ▸ hz.1)).2
  have hplan_room : (T.test i').ordinary.value z ∈
      layerPlanRoom X C hC A word (layerRequestPlan X C hC A word R').working :=
    fitPlanRoom_inside (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest
      (layerPlanRoom X C hC A word
        (buildInitialSourcePlan (layerCore X C hC A word) R').toPlannedPacketRequest.working)
      (isOpen_layerPlanRoom X C hC A word _) (germ_mem_layerPlanRoom X C hC A word _) hplan
  have hw0 : layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀) ∈
      layerBoundedBox S (B.amplitude - layerBoxMargin B A) (B.inputRadius - layerBoxMargin B A)
        (B.parameterRadius - layerBoxMargin B A) := by
    rw [hx₀ord_eq]
    exact hplan_room.1.2
  -- the bounded point stays in the shrunk box on the polarisation ball
  have hw_ball : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x) ∈
        layerBoundedBox S (B.amplitude - μ) (B.inputRadius - μ) (B.parameterRadius - μ) := by
    intro x hx
    obtain ⟨-, -, hbpt, -, -, -⟩ := hmotion_ball x hx
    have hmem : ‖layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x) -
        layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀)‖ ≤ μ / 2 :=
      le_trans hbpt hεmot_μ
    simp only [layerBoundedBox, Set.mem_setOf_eq] at hw0 ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hw0
    set w' := layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x) with hw'
    set w0 := layerBoundedPointAt (layerChartData A) (complexOrdinaryPart x₀) with hw0def
    have hd1 : ‖w'.1 - w0.1‖ ≤ μ / 2 := by
      have ha := norm_fst_le (w' - w0)
      rw [hw', hw0def] at ha
      simpa [Prod.fst_sub] using ha.trans hmem
    have hd2 : ‖w'.2.1 - w0.2.1‖ ≤ μ / 2 := by
      have ha := norm_snd_le (w' - w0)
      have hb := norm_fst_le ((w' - w0).2)
      rw [hw', hw0def] at ha hb
      simpa [Prod.fst_sub, Prod.snd_sub] using (hb.trans ha).trans hmem
    have hd3 : ‖w'.2.2.1 - w0.2.2.1‖ ≤ μ / 2 := by
      have ha := norm_snd_le (w' - w0)
      have hb := norm_snd_le ((w' - w0).2)
      have hc := norm_fst_le (((w' - w0).2).2)
      rw [hw', hw0def] at ha hb hc
      simpa [Prod.fst_sub, Prod.snd_sub] using (hc.trans (hb.trans ha)).trans hmem
    have hd4 : ‖w'.2.2.2 - w0.2.2.2‖ ≤ μ / 2 := by
      have ha := norm_snd_le (w' - w0)
      have hb := norm_snd_le ((w' - w0).2)
      have hc := norm_snd_le (((w' - w0).2).2)
      rw [hw', hw0def] at ha hb hc
      simpa [Prod.snd_sub] using (hc.trans (hb.trans ha)).trans hmem
    have hm2 : μ = layerBoxMargin B A / 2 := hμ
    refine ⟨?_, ?_, ?_, ?_⟩
    · have htri := norm_add_le (w'.1 - w0.1) w0.1
      have heq : (w'.1 - w0.1) + w0.1 = w'.1 := sub_add_cancel w'.1 w0.1
      rw [heq] at htri
      linarith
    · have htri := norm_add_le (w'.2.1 - w0.2.1) w0.2.1
      have heq : (w'.2.1 - w0.2.1) + w0.2.1 = w'.2.1 := sub_add_cancel w'.2.1 w0.2.1
      rw [heq] at htri
      linarith
    · have htri := norm_add_le (w'.2.2.1 - w0.2.2.1) (w0.2.2.1 - (S.base.stateCenter : ℂ))
      have heq : (w'.2.2.1 - w0.2.2.1) + (w0.2.2.1 - (S.base.stateCenter : ℂ)) =
          w'.2.2.1 - (S.base.stateCenter : ℂ) := by ring
      rw [heq] at htri
      linarith
    · have htri := norm_add_le (w'.2.2.2 - w0.2.2.2)
          (w0.2.2.2 - complexify S.base.parameterCenter)
      have heq : (w'.2.2.2 - w0.2.2.2) + (w0.2.2.2 - complexify S.base.parameterCenter) =
          w'.2.2.2 - complexify S.base.parameterCenter := by ring
      rw [heq] at htri
      linarith
  -- the doubled chart on the ball: ordinary domain, wide room, clock motion
  have hY2dom : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      complexOrdinaryPart x ∈ Y2.ordinaryDomain := by
    intro x hx
    obtain ⟨hbase, hball2, -, -, -, -⟩ := hmotion_ball x hx
    have h4 : complexOrdinaryPart x ∈ (layerBaseChartData A).ordinaryDomain :=
      hball4 (Metric.ball_subset_ball (by have := layerChartRadius_pos A; linarith) hball2)
    exact ⟨⟨⟨hbase.1.1, hball2⟩, h4.1.2⟩, h4.2⟩
  have hΘ0 : ‖layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
      ((layerLeadNode A).val + 1) x₀)‖ < 1 / 4 := by
    have h := hprefixdom.1.2.2.2
    exact h
  have hbox2 : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      layerBoundedPointAt Y2 (complexOrdinaryPart x) ∈
        layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) := by
    intro x hx
    exact layerBoundedBox_mono (by linarith [hμpos.le, B.amplitude_positive])
      (by linarith [hμpos.le, B.input_positive])
      (by linarith [hμpos.le, B.parameter_positive]) (hw_ball x hx)
  have hΘmotion : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      ‖layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
          ((layerLeadNode A).val + 1) x) -
        layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
          ((layerLeadNode A).val + 1) x₀)‖ ≤ 1 / 8 := by
    intro x hx
    have hscale : ∀ l : Fin m, (layerLeadNode A).val + 1 ≤ l.val →
        ‖flagScales ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρc) x l -
          flagScales ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρc) x₀ l‖ ≤ εmot := by
      intro l hl
      obtain ⟨-, -, -, -, hsc, -⟩ := hmotion_ball x hx
      exact hsc l (by omega)
    have hbg : ∀ l, ‖((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρc).background
          (complexOrdinaryPart x) l -
        ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρc).background
          (complexOrdinaryPart x₀) l‖ ≤ εmot := by
      have hρm' : ‖x - x₀‖ < εmot / (C₀m * W) ^ (m + 1) := lt_of_lt_of_le hx hρ_le_ρm
      obtain ⟨-, -, -, hbd, -, -, -⟩ :=
        hmot (layerLeadNode A) W εmot hW1 hεmot_pos (by linarith [hεmot_half]) x₀ x hx₀ord
          hWscales_i hρm'
      exact hbd
    have hclk : ‖Y2.clock.value (complexOrdinaryPart x) -
        Y2.clock.value (complexOrdinaryPart x₀)‖ ≤ εmot := by
      obtain ⟨-, -, -, hclk, -, -⟩ := hmotion_ball x hx
      exact hclk
    have hK0 : ‖Y2.clock.value (complexOrdinaryPart x₀)‖ ≤ Ko + 1 := by
      have hx0Y2 : complexOrdinaryPart x₀ ∈ Y2.ordinaryDomain :=
        hY2dom x₀ (by simpa using hρ_pos)
      have := hKo (complexOrdinaryPart x₀) hx0Y2
      linarith
    have hmot := hκ₁motion 1 εmot x₀ x hεmot_pos.le (by norm_num) hεmot_κ
      (fun t ht => hlate t ht) hscale hbg hK0 hclk
    have hκ : κ₁ * εmot * (1 + 1) ≤ 1 / 8 := by
      have h := mul_le_mul_of_nonneg_right hεmot_θ hκ₁pos.le
      have h16 : (1 / (16 * κ₁)) * κ₁ = 1 / 16 := by field_simp
      rw [h16] at h
      linarith
    exact hmot.trans hκ
  -- the clock is nonvanishing on the ball
  have hqne : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x ≠ 0 := by
    intro x hx h0
    have hre : (0 : ℝ) <
        (flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock
          x).re := by
      have h1 : (flagComplexClock (layerChartExtension A) (A.clockExpression 0)
            (layerChartData A).clock x).re ≥
          (flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock
            x₀).re - ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0)
            (layerChartData A).clock x - flagComplexClock (layerChartExtension A)
            (A.clockExpression 0) (layerChartData A).clock x₀‖ := by
        have h := Complex.re_le_norm (flagComplexClock (layerChartExtension A) (A.clockExpression 0)
          (layerChartData A).clock x₀ - flagComplexClock (layerChartExtension A) (A.clockExpression 0)
          (layerChartData A).clock x)
        simp only [Complex.sub_re] at h
        have hnorm : ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0)
            (layerChartData A).clock x₀ - flagComplexClock (layerChartExtension A)
            (A.clockExpression 0) (layerChartData A).clock x‖ =
          ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock
            x - flagComplexClock (layerChartExtension A) (A.clockExpression 0)
            (layerChartData A).clock x₀‖ := norm_sub_rev _ _
        linarith [h, hnorm]
      have h2 : (flagComplexClock (layerChartExtension A) (A.clockExpression 0)
          (layerChartData A).clock x₀).re > 2 := lt_of_le_of_lt hthr2' (by simpa using hqsec.1)
      have h3 : ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0)
          (layerChartData A).clock x - flagComplexClock (layerChartExtension A)
          (A.clockExpression 0) (layerChartData A).clock x₀‖ ≤ ηs :=
        le_trans (hclock_motion x hx) hclock_mot
      linarith [hηs_half]
    rw [h0] at hre
    simp at hre
  -- the child identity holds on the whole polarisation ball (analytic continuation)
  have hchild_ball : ∀ x : ComplexSpace (n + k), x ∈ Metric.ball x₀ ρ →
      ∀ κ : ℕ, κ < Kc → ∀ d : ℕ,
      Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
          flagScales (layerChartExtension A) x (layerLeadNode A)) *
        (layerPresentation X C word Y2 κ d).extract
          ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) x =
      Complex.exp (-(κ : ℂ) *
          flagComplexClock ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρc)
            (A.clockExpression 0) Y2.clock x) *
        ∑ ℓ ∈ Finset.range (κ + 1),
          flagComplexClock ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρc)
            (A.clockExpression 0) Y2.clock x ^ ℓ *
            (layerJetCoefficient C word X.coefficient κ ℓ d
              (layerBoundedPointAt Y2 (complexOrdinaryPart x)) *
              (flagComplexClock ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρc)
                (A.clockExpression 0) Y2.clock x)⁻¹ ^ d) := by
    intro x hx κ hκ d
    have hball : ∀ y : ComplexSpace (n + k), y ∈ Metric.ball x₀ ρ →
        ‖y - x₀‖ < ρ := fun y hy => by rwa [Metric.mem_ball, dist_eq_norm] at hy
    have hdomB : ∀ y : ComplexSpace (n + k), ‖y - x₀‖ < ρ →
        complexOrdinaryPart y ∈ Y2.ordinaryDomain := hY2dom
    have hwideB : ∀ y : ComplexSpace (n + k), ‖y - x₀‖ < ρ →
        y ∈ layerWideDomain X C word Y2 ((layerLeadNode A).val + 1) := by
      intro y hy
      refine ⟨hdomB y hy, ?_⟩
      refine ⟨hdomB y hy, hbox2 y hy, ?_⟩
      have hm := hΘmotion y hy
      have hlt1 : ‖layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
          ((layerLeadNode A).val + 1) y)‖ ≤
          ‖layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
            ((layerLeadNode A).val + 1) x₀)‖ + 1 / 8 := by
        have h := norm_add_le (layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
          ((layerLeadNode A).val + 1) y) - layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
            ((layerLeadNode A).val + 1) x₀))
          (layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
            ((layerLeadNode A).val + 1) x₀))
        have he : layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
              ((layerLeadNode A).val + 1) y) - layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
                ((layerLeadNode A).val + 1) x₀) +
            layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
              ((layerLeadNode A).val + 1) x₀) =
            layerTheta Y2 ((layerPresentation X C word Y2 0 0).pointAt
              ((layerLeadNode A).val + 1) y) := by ring
        rw [he] at h
        linarith [hm, h]
      linarith [hΘ0]
    set qC : ComplexSpace (n + k) → ℂ := fun y =>
      flagComplexClock ((layerBaseExtension D).restrict (2 * layerChartRadius A) h2ρc)
        (A.clockExpression 0) Y2.clock y with hqC
    set F : ComplexSpace (n + k) → ℂ := fun y =>
      Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
          flagScales (layerChartExtension A) y (layerLeadNode A)) *
        (layerPresentation X C word Y2 κ d).extract
          ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) y with hF
    set Gf : ComplexSpace (n + k) → ℂ := fun y =>
      Complex.exp (-(κ : ℂ) * qC y) *
        ∑ ℓ ∈ Finset.range (κ + 1), qC y ^ ℓ *
          (layerJetCoefficient C word X.coefficient κ ℓ d
            (layerBoundedPointAt Y2 (complexOrdinaryPart y)) * (qC y)⁻¹ ^ d) with hGf
    have hFana : AnalyticOnNhd ℂ F (Metric.ball x₀ ρ) := by
      intro y hy
      have hyρ := hball y hy
      have hbase : complexOrdinaryPart y ∈ (layerBaseExtension D).domain :=
        (hdomB y hyρ).1.1.1
      have hsc : AnalyticAt ℂ (fun z : ComplexSpace (n + k) =>
          (-((layerLeadCoeff A * κ : ℝ) : ℂ)) *
            flagScales (layerBaseExtension D) z (layerLeadNode A)) y :=
        analyticAt_const.mul ((analyticOnNhd_flagScales (layerBaseExtension D)
          (layerLeadNode A)) y hbase)
      have he : AnalyticAt ℂ (fun z : ComplexSpace (n + k) =>
          Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
            flagScales (layerChartExtension A) z (layerLeadNode A))) y := hsc.cexp
      have hext : AnalyticAt ℂ (fun z : ComplexSpace (n + k) =>
          (layerPresentation X C word Y2 κ d).extract
            ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) z) y :=
        (layerWidePresentation X C word Y2 κ d).analyticOnNhd_extract
          ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) y (hwideB y hyρ)
      rw [hF]
      exact he.mul hext
    have hGana' : AnalyticOnNhd ℂ Gf (Metric.ball x₀ ρ) := by
      intro y hy
      have hyρ := hball y hy
      have hdom := hdomB y hyρ
      have hq : AnalyticAt ℂ qC y := by
        rw [hqC]
        exact (leadClock_analyticOnNhd Y2) y ⟨⟨hdom.1.1.1, hdom.1.1.2⟩, hdom.1.2⟩
      have hqne' : qC y ≠ 0 := by
        rw [hqC]
        exact hqne y hyρ
      have hexp : AnalyticAt ℂ (fun z => Complex.exp (-(κ : ℂ) * qC z)) y := by
        have h1 : AnalyticAt ℂ (fun z => -(κ : ℂ) * qC z) y := by
          have h0 : AnalyticAt ℂ (fun z => (κ : ℂ) * qC z) y := analyticAt_const.mul hq
          exact h0.neg.congr (Filter.Eventually.of_forall (fun z => by simp [neg_mul]))
        exact h1.cexp.congr (Filter.Eventually.of_forall (fun z => rfl))
      have hsum : AnalyticAt ℂ (fun z => ∑ ℓ ∈ Finset.range (κ + 1), qC z ^ ℓ *
          (layerJetCoefficient C word X.coefficient κ ℓ d
            (layerBoundedPointAt Y2 (complexOrdinaryPart z)) * (qC z)⁻¹ ^ d)) y := by
        refine Finset.analyticAt_fun_sum _ (fun ℓ _ => ?_)
        have hpow : AnalyticAt ℂ (fun z => qC z ^ ℓ) y := hq.pow ℓ
        have hinv : AnalyticAt ℂ (fun z => (qC z)⁻¹ ^ d) y := (hq.inv hqne').pow _
        have hcoef : AnalyticAt ℂ (fun z => layerJetCoefficient C word X.coefficient κ ℓ d
            (layerBoundedPointAt Y2 (complexOrdinaryPart z))) y := by
          have h := (leadCoeff_analyticOnNhd X Y2 word κ ℓ d (complexOrdinaryPart y)
            ⟨hdom, hbox2 y hyρ⟩).comp (analyticAt_complexOrdinaryPart' y)
          exact h.congr (Filter.Eventually.of_forall (fun z => rfl))
        exact hpow.mul (hcoef.mul hinv)
      rw [hGf]
      exact hexp.mul hsum
    have hO : IsOpen ((layerPresentation X C word Y2 κ d).extractDomain
        ((layerLeadNode A).val + 1)) :=
      (layerPresentation X C word Y2 κ d).isOpen_extractDomain _
    have hx0O : x₀ ∈ (layerPresentation X C word Y2 κ d).extractDomain
        ((layerLeadNode A).val + 1) := by
      refine ⟨hY2dom x₀ (by simpa using hρ_pos), ?_⟩
      refine ⟨hY2dom x₀ (by simpa using hρ_pos), ?_, hΘ0⟩
      exact layerBoundedBox_mono (by linarith [B.amplitude_positive])
        (by linarith [B.input_positive]) (by linarith [B.parameter_positive]) hw0
    have hfg : F =ᶠ[𝓝 x₀] Gf := by
      refine Filter.eventually_of_mem (hO.mem_nhds hx0O) (fun z hz => ?_)
      rw [hF, hGf, hqC]
      exact layer_lead_child_identity X C word Y2 κ d hlt hz
    have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hFana hGana'
      (convex_ball x₀ ρ).isPreconnected (Metric.mem_ball_self hρ_pos) hfg hx
    rw [hF, hGf, hqC] at heq
    exact heq
  -- motion of the leading scale on the ball
  have hmotion_Z : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      ‖flagScales (layerChartExtension A) x (layerLeadNode A) -
        flagScales (layerChartExtension A) x₀ (layerLeadNode A)‖ ≤ εmot := by
    intro x hx
    obtain ⟨-, -, -, -, hsc, -⟩ := hmotion_ball x hx
    exact hsc (layerLeadNode A) le_rfl
  have hM16 : (16 : ℝ) ≤ Mgeo := by rw [hMgeo]; exact le_max_left _ _
  have hZ0_16 : (16 : ℝ) ≤ Z0 := le_trans (le_trans hM16 hrge) hrZ0
  have hεmot_Z : εmot ≤ Z0 / 24 := by linarith [hεmot_half, hZ0_16]
  have hmaxerr : (T.test i').geometry.error.value z.re ≤ 1 / 8 :=
    (T.geometry_error_bound i' z.re ((T.test i').cut_le_re_of_mem_room (hj.symm ▸ hz.1))).trans
      hready_err
  -- later scales at the test input are exponentially small against the leading one
  have hratio : ∀ l : Fin m, layerLeadNode A < l →
      ‖flagScales (layerChartExtension A) x₀ l‖ ≤
        Real.exp (1 / 4) * Real.exp (-g₀) * Z0 := by
    intro l hl
    have hlog_real := (T.test i').geometry.angular_real t.sign (layerLeadNode A) l z
      (le_of_lt hl) hz.1
    have hgapil : g₀ ≤ (T.test i').path.referenceLog (layerLeadNode A) z.re -
        (T.test i').path.referenceLog l z.re := hready_gap (layerLeadNode A) l hl
    have hlog_i := (T.test i').geometry.angular_real t.sign (layerLeadNode A)
      (layerLeadNode A) z le_rfl hz.1
    have hZi_low : Real.exp ((T.test i').path.referenceLog (layerLeadNode A) z.re - 1 / 8) ≤ Z0 := by
      have hb := (abs_le.mp hlog_i).1
      rw [hZ0, hscale_eq (layerLeadNode A)]
      simp only [BandDetermination.scale, Complex.norm_exp]
      exact Real.exp_le_exp.mpr (by linarith)
    have hZnorm : ‖flagScales (layerChartExtension A) x₀ l‖ ≤
        Real.exp ((T.test i').path.referenceLog l z.re + 1 / 8) := by
      rw [hscale_eq l]
      simp only [BandDetermination.scale, Complex.norm_exp]
      exact Real.exp_le_exp.mpr (by
        have hb := (abs_le.mp hlog_real).2
        linarith)
    have hsplit : Real.exp ((T.test i').path.referenceLog l z.re + 1 / 8) =
        Real.exp (((T.test i').path.referenceLog l z.re -
          (T.test i').path.referenceLog (layerLeadNode A) z.re) + 1 / 4) *
          Real.exp ((T.test i').path.referenceLog (layerLeadNode A) z.re - 1 / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ‖flagScales (layerChartExtension A) x₀ l‖
        ≤ Real.exp ((T.test i').path.referenceLog l z.re + 1 / 8) := hZnorm
      _ = Real.exp (((T.test i').path.referenceLog l z.re -
            (T.test i').path.referenceLog (layerLeadNode A) z.re) + 1 / 4) *
          Real.exp ((T.test i').path.referenceLog (layerLeadNode A) z.re - 1 / 8) := hsplit
      _ ≤ Real.exp (-g₀ + 1 / 4) * Z0 := by
          refine mul_le_mul ?_ hZi_low (Real.exp_pos _).le (Real.exp_pos _).le
          exact Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (1 / 4) * Real.exp (-g₀) * Z0 := by rw [Real.exp_add]; ring
  -- the small-factor algebra for the later scales
  have hexpg₀ : Real.exp (-g₀) =
      1 / (48 * (Cc + 1) / layerLeadCoeff A * Real.exp (1 / 4) + 1) := by
    rw [hg₀, Real.exp_neg, Real.exp_log (by positivity)]
    exact inv_eq_one_div _
  have hCc_ratio : Cc * (Real.exp (1 / 4) * Real.exp (-g₀)) ≤ layerLeadCoeff A / 16 := by
    have hCc0 : 0 ≤ Cc := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hx_pos : 0 < 48 * (Cc + 1) / layerLeadCoeff A * Real.exp (1 / 4) := by
      have h1 : (0 : ℝ) < Cc + 1 := by linarith
      have h2 : (0 : ℝ) < 48 * (Cc + 1) := by linarith
      exact mul_pos (div_pos h2 hA₀) (Real.exp_pos _)
    have hexpg_le : Real.exp (-g₀) ≤
        layerLeadCoeff A / (48 * (Cc + 1) * Real.exp (1 / 4)) := by
      rw [hexpg₀]
      refine (one_div_le_one_div_of_le hx_pos (by linarith)).trans_eq ?_
      field_simp
    have he4 : 0 < Real.exp (1 / 4) := Real.exp_pos _
    have hCc0 : 0 ≤ Cc := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h1 : Cc * (Real.exp (1 / 4) * (layerLeadCoeff A /
        (48 * (Cc + 1) * Real.exp (1 / 4)))) = Cc * layerLeadCoeff A / (48 * (Cc + 1)) := by
      field_simp
    have h2 : Cc * layerLeadCoeff A / (48 * (Cc + 1)) ≤ layerLeadCoeff A / 16 := by
      rw [div_le_iff₀ (by positivity : (0:ℝ) < 48 * (Cc + 1))]
      nlinarith [hCc0, hA₀.le]
    calc Cc * (Real.exp (1 / 4) * Real.exp (-g₀))
        ≤ Cc * (Real.exp (1 / 4) * (layerLeadCoeff A / (48 * (Cc + 1) * Real.exp (1 / 4)))) := by
          refine mul_le_mul_of_nonneg_left ?_ hCc0
          exact mul_le_mul_of_nonneg_left hexpg_le he4.le
      _ = Cc * layerLeadCoeff A / (48 * (Cc + 1)) := h1
      _ ≤ layerLeadCoeff A / 16 := h2
  -- the clock is comparable to the leading scaled clock on the ball
  have hq_close : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x -
        (layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A)‖ ≤
        (layerLeadCoeff A / 4) * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := by
    intro x hx
    have hsplit : flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x -
          (layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A) =
        (∑ l ∈ Finset.univ.erase (layerLeadNode A),
          (clockCoefficients (A.clockExpression 0) l : ℂ) *
            flagScales (layerChartExtension A) x l) +
          (layerChartData A).clock.value (complexOrdinaryPart x) := by
      unfold flagComplexClock
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (layerLeadNode A))]
      have hci : (clockCoefficients (A.clockExpression 0) (layerLeadNode A) : ℂ) =
          (layerLeadCoeff A : ℂ) := by rw [hcoeff]; rfl
      rw [hci]
      ring
    rw [hsplit]
    have hterm : ∀ l ∈ Finset.univ.erase (layerLeadNode A),
        ‖(clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales (layerChartExtension A) x l‖ ≤
          |clockCoefficients (A.clockExpression 0) l| *
            (Real.exp (1 / 4) * Real.exp (-g₀) * Z0 + εmot) := by
      intro l hl
      have hlne : l ≠ layerLeadNode A := (Finset.mem_erase.mp hl).1
      rcases lt_or_gt_of_ne hlne with hlt | hgt
      · have hz0 := hczero l hlt
        rw [hz0]
        simp
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 := hratio l hgt
        obtain ⟨-, -, -, -, hsc, -⟩ := hmotion_ball x hx
        have hm2 : ‖flagScales (layerChartExtension A) x l -
            flagScales (layerChartExtension A) x₀ l‖ ≤ εmot := hsc l (le_of_lt hgt)
        have h2 : ‖flagScales (layerChartExtension A) x l‖ ≤
            ‖flagScales (layerChartExtension A) x₀ l‖ + εmot := by
          have h := norm_add_le (flagScales (layerChartExtension A) x l -
            flagScales (layerChartExtension A) x₀ l) (flagScales (layerChartExtension A) x₀ l)
          have heq : flagScales (layerChartExtension A) x l -
              flagScales (layerChartExtension A) x₀ l + flagScales (layerChartExtension A) x₀ l =
            flagScales (layerChartExtension A) x l := by ring
          rw [heq] at h
          linarith
        linarith
    have hsum : ‖∑ l ∈ Finset.univ.erase (layerLeadNode A),
        (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales (layerChartExtension A) x l‖ ≤
        Cc * (Real.exp (1 / 4) * Real.exp (-g₀) * Z0 + εmot) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ l ∈ Finset.univ.erase (layerLeadNode A),
            ‖(clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales (layerChartExtension A) x l‖
          ≤ ∑ l ∈ Finset.univ.erase (layerLeadNode A),
              |clockCoefficients (A.clockExpression 0) l| *
                (Real.exp (1 / 4) * Real.exp (-g₀) * Z0 + εmot) := Finset.sum_le_sum hterm
        _ ≤ Cc * (Real.exp (1 / 4) * Real.exp (-g₀) * Z0 + εmot) := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            calc ∑ l ∈ Finset.univ.erase (layerLeadNode A),
                  |clockCoefficients (A.clockExpression 0) l|
                ≤ ∑ l ∈ Finset.univ, |clockCoefficients (A.clockExpression 0) l| :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                    (fun _ _ _ => abs_nonneg _)
              _ = Cc := hCc.symm
    have ho : ‖(layerChartData A).clock.value (complexOrdinaryPart x)‖ ≤ Ko := by
      have hxY2 : complexOrdinaryPart x ∈ Y2.ordinaryDomain := hY2dom x hx
      exact hKo (complexOrdinaryPart x) hxY2
    have hZx : (3 / 4 : ℝ) * Z0 ≤ ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := by
      have hm := hmotion_Z x hx
      have h := norm_sub_norm_le (flagScales (layerChartExtension A) x₀ (layerLeadNode A))
        (flagScales (layerChartExtension A) x (layerLeadNode A))
      rw [norm_sub_rev] at h
      rw [← hZ0] at h
      linarith [hεmot_Z]
    have hsum_small : Cc * (Real.exp (1 / 4) * Real.exp (-g₀) * Z0) ≤
        (layerLeadCoeff A / 16) * Z0 := by
      have h := mul_le_mul_of_nonneg_right hCc_ratio hZ0pos.le
      calc Cc * (Real.exp (1 / 4) * Real.exp (-g₀) * Z0)
          = Cc * (Real.exp (1 / 4) * Real.exp (-g₀)) * Z0 := by ring
        _ ≤ (layerLeadCoeff A / 16) * Z0 := h
    have hMge : (32 * (Cc + Ko + 1)) / layerLeadCoeff A + 4 ≤ Mgeo := by
      rw [hMgeo]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
    have hCZ : 32 * (Cc + Ko + 1) / layerLeadCoeff A + 4 ≤ Z0 :=
      le_trans hMge (le_trans hrge hrZ0)
    have h2CZ : 32 * (Cc + Ko + 1) / layerLeadCoeff A ≤ Z0 := by linarith
    have h2mul : 32 * (Cc + Ko + 1) ≤ layerLeadCoeff A * Z0 := by
      have h := mul_le_mul_of_nonneg_right h2CZ hA₀.le
      rw [div_mul_cancel₀ _ hA₀.ne'] at h
      simpa [mul_comm] using h
    have hCc0 : 0 ≤ Cc := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have hAZpos : (0 : ℝ) < layerLeadCoeff A * Z0 := mul_pos hA₀ hZ0pos
    have hbigAZ := lead_small_big Cc Ko (layerLeadCoeff A * Z0) hCc0 hAZpos h2mul
    have hbig : Cc / 2 + Ko ≤ (layerLeadCoeff A / 16) * Z0 := by linarith
    have hrest : Cc * εmot + Ko ≤ (layerLeadCoeff A / 16) * Z0 :=
      lead_small_rest Cc εmot Ko ((layerLeadCoeff A / 16) * Z0) hCc0 hεmot_half hbig
    have htri := norm_add_le
      (∑ l ∈ Finset.univ.erase (layerLeadNode A),
        (clockCoefficients (A.clockExpression 0) l : ℂ) * flagScales (layerChartExtension A) x l)
      ((layerChartData A).clock.value (complexOrdinaryPart x))
    refine htri.trans ?_
    have hsum2 : Cc * (Real.exp (1 / 4) * Real.exp (-g₀) * Z0 + εmot) =
        Cc * (Real.exp (1 / 4) * Real.exp (-g₀) * Z0) + Cc * εmot := by ring
    have hmid : Cc * (Real.exp (1 / 4) * Real.exp (-g₀) * Z0 + εmot) + Ko ≤
        (layerLeadCoeff A / 8) * Z0 := by
      rw [hsum2]; linarith
    have hAX0 : (0 : ℝ) ≤ layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ :=
      mul_nonneg hA₀.le (norm_nonneg _)
    have hX3 : 3 * (layerLeadCoeff A * Z0) ≤
        4 * (layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖) := by
      have h := mul_le_mul_of_nonneg_left hZx hA₀.le
      linarith [h]
    have hfinAZ := lead_small_fin (layerLeadCoeff A * Z0)
      (layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖) hAX0 hX3
    have hfin : (layerLeadCoeff A / 8) * Z0 ≤
        (layerLeadCoeff A / 4) * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := by
      linarith [hfinAZ]
    linarith [hsum, ho, hmid, hfin]
  -- the clock modulus is comparable to the leading scale
  have hq_bounds : ∀ x : ComplexSpace (n + k), ‖x - x₀‖ < ρ →
      (9 / 16 : ℝ) * layerLeadCoeff A * Z0 ≤
          ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x‖ ∧
        ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x‖ ≤
          (25 / 16 : ℝ) * layerLeadCoeff A * Z0 := by
    intro x hx
    have hc := hq_close x hx
    have hZx : (3 / 4 : ℝ) * Z0 ≤ ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := by
      have hm := hmotion_Z x hx
      have h := norm_sub_norm_le (flagScales (layerChartExtension A) x₀ (layerLeadNode A))
        (flagScales (layerChartExtension A) x (layerLeadNode A))
      rw [norm_sub_rev] at h
      rw [← hZ0] at h
      linarith [hεmot_Z]
    have hZx_up : ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ ≤ (5 / 4 : ℝ) * Z0 := by
      have hm := hmotion_Z x hx
      have h := norm_sub_norm_le (flagScales (layerChartExtension A) x (layerLeadNode A))
        (flagScales (layerChartExtension A) x₀ (layerLeadNode A))
      rw [← hZ0] at h
      linarith [hεmot_Z]
    have hA16 : ‖(layerLeadCoeff A : ℂ) *
        flagScales (layerChartExtension A) x (layerLeadNode A)‖ =
        layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hA₀.le]
    have hcl : ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x -
          (layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A)‖ ≤
        (layerLeadCoeff A / 4) * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := hc
    have hAZ0 : (0 : ℝ) ≤ layerLeadCoeff A * Z0 := mul_nonneg hA₀.le hZ0pos.le
    have hAX0 : (0 : ℝ) ≤ layerLeadCoeff A *
        ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ :=
      mul_nonneg hA₀.le (norm_nonneg _)
    have hX3 : 3 * (layerLeadCoeff A * Z0) ≤
        4 * (layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖) := by
      have h := mul_le_mul_of_nonneg_left hZx hA₀.le
      linarith [h]
    have hX5 : layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ ≤
        (5 / 4) * (layerLeadCoeff A * Z0) := by
      have h := mul_le_mul_of_nonneg_left hZx_up hA₀.le
      linarith [h]
    constructor
    · have h := norm_sub_norm_le ((layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A))
        ((layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A) -
          flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x)
      have heq : (layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A) -
          ((layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A) -
            flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x) =
          flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x := by ring
      rw [heq, hA16] at h
      have h2 : ‖(layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A) -
          flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x‖ ≤
          (layerLeadCoeff A / 4) * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := by
        rw [norm_sub_rev]; exact hcl
      have h2m : 4 * ‖(layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A) -
          flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x‖ ≤
          layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := by
        linarith [h2]
      have hq : (3 / 4) * (layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖) ≤
          ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x‖ := by
        linarith [h, h2m]
      have := lead_small_lower (layerLeadCoeff A * Z0)
        (layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖)
        ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x‖
        hAZ0 hX3 hq
      linarith [this]
    · have h := norm_add_le
        (flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x -
          (layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A))
        ((layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A))
      have heq : flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x -
          (layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A) +
          (layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A) =
          flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x := by ring
      rw [heq, hA16] at h
      have h2 : ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x -
          (layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A)‖ ≤
          (layerLeadCoeff A / 4) * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := hcl
      have h2m : 4 * ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x -
          (layerLeadCoeff A : ℂ) * flagScales (layerChartExtension A) x (layerLeadNode A)‖ ≤
          layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖ := by
        linarith [h2]
      have hq : ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x‖ ≤
          (5 / 4) * (layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖) := by
        linarith [h, h2m]
      have := lead_small_upper (layerLeadCoeff A * Z0)
        (layerLeadCoeff A * ‖flagScales (layerChartExtension A) x (layerLeadNode A)‖)
        ‖flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x‖
        hX5 hq
      linarith [this]
  -- small abbreviations for the leading clock and the polarised leading modulus
  let leadClock : ComplexSpace (n + k) → ℂ := fun x =>
    flagComplexClock (layerChartExtension A) (A.clockExpression 0) (layerChartData A).clock x
  let leadPolSq : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ := fun p =>
    (flagScales (layerChartExtension A) p.1 (layerLeadNode A) *
      star (flagScales (layerChartExtension A) (star p.2) (layerLeadNode A))) ^ (1 / 2 : ℂ)
  have hZ0ge : εmot ≤ Z0 := by linarith [hZ0_16, hεmot_half]
  have hsq : ∀ p : ComplexSpace (n + k) × ComplexSpace (n + k),
      p ∈ Metric.ball (x₀, star x₀) ρ → ‖leadPolSq p - (Z0 : ℂ)‖ ≤ 3 * εmot := by
    intro p hp
    have hx : ‖p.1 - x₀‖ < ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      simpa [dist_eq_norm] using hp.1
    have hy : ‖star p.2 - x₀‖ < ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      have h2 := hp.2
      rw [dist_eq_norm] at h2
      have he : star p.2 - x₀ = star (p.2 - star x₀) := by rw [star_sub, star_star]
      rw [he, norm_star]
      exact h2
    have hZx := hmotion_Z p.1 hx
    have hZy := hmotion_Z (star p.2) hy
    exact lead_cpow_close (flagScales (layerChartExtension A) p.1 (layerLeadNode A))
      (flagScales (layerChartExtension A) (star p.2) (layerLeadNode A))
      (flagScales (layerChartExtension A) x₀ (layerLeadNode A)) Z0 εmot
      hZ0 hZ0pos hεmot_pos.le hZ0ge hZx hZy
  have hvars : ∀ p : ComplexSpace (n + k) × ComplexSpace (n + k),
      p ∈ Metric.ball (x₀, star x₀) ρ →
      (∀ κ < Kc, |((layerProportion X C word κ : ℂ) *
          ((layerLeadCoeff A : ℂ) * leadPolSq p)).im| ≤ Real.pi / 4) ∧
      (∀ κ < Kc,
        1 / 2 * layerProportion X C word κ * ‖leadClock p.1‖ ≤
          ((layerProportion X C word κ : ℂ) * ((layerLeadCoeff A : ℂ) * leadPolSq p)).re ∧
        ((layerProportion X C word κ : ℂ) * ((layerLeadCoeff A : ℂ) * leadPolSq p)).re ≤
          2 * layerProportion X C word κ * ‖leadClock p.1‖) := by
    intro p hp
    have hx : ‖p.1 - x₀‖ < ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      simpa [dist_eq_norm] using hp.1
    have hs := hsq p hp
    have hqb := hq_bounds p.1 hx
    have haux := fun κ (hκ : κ < Kc) => lead_vars_pt (leadPolSq p) ‖leadClock p.1‖ Z0 εmot Pmax
      (layerLeadCoeff A) (layerProportion X C word κ)
      (layerProportion_pos X C word κ).1.le
      (Finset.le_sup' (f := fun κ => layerProportion X C word κ) (Finset.mem_range.mpr hκ))
      hA₀ hεmot_pos.le (by linarith [hεmot_Z]) hεmot_π hs hqb.1 hqb.2
    exact ⟨fun κ hκ => (haux κ hκ).1, fun κ hκ => (haux κ hκ).2⟩
  -- the charge series of the polarised prefix, in the soft-bound form
  have hterm : ∀ p : ComplexSpace (n + k) × ComplexSpace (n + k),
      p ∈ Metric.ball (x₀, star x₀) ρ → ∀ κ : ℕ, κ < Kc →
      Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
          flagScales (layerChartExtension A) p.1 (layerLeadNode A)) *
        layerPolarizedPrefix X C word A ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) p =
      Complex.exp (-(κ : ℂ) * leadClock p.1) *
        ∑ ℓ ∈ Finset.range (κ + 1), leadClock p.1 ^ ℓ *
          ∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
            layerJetCoefficient C word X.coefficient κ ℓ d
              (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
            (leadClock p.1)⁻¹ ^ d := by
    intro p hp κ hκ
    have hx : ‖p.1 - x₀‖ < ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      simpa [dist_eq_norm] using hp.1
    have hchild : ∀ d : ℕ,
        Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
            flagScales (layerChartExtension A) p.1 (layerLeadNode A)) *
          (layerPresentation X C word (layerChartData A) κ d).extract
            ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) p.1 =
        Complex.exp (-(κ : ℂ) * leadClock p.1) *
          ∑ ℓ ∈ Finset.range (κ + 1), leadClock p.1 ^ ℓ *
            (layerJetCoefficient C word X.coefficient κ ℓ d
              (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
              (leadClock p.1)⁻¹ ^ d) := by
      intro d
      have hpb : p.1 ∈ Metric.ball x₀ ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hx
      exact hchild_ball p.1 hpb κ hκ d
    have hprefix : layerPolarizedPrefix X C word A ((layerLeadNode A).val + 1) hlt
        (layerLeadPrefix A κ) p =
        ∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
            ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
          (layerPresentation X C word (layerChartData A) κ d).extract
            ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) p.1 := by
      unfold layerPolarizedPrefix
      refine tsum_congr fun d => ?_
      rw [layerCharge_layerLeadPrefix]
    -- summability of the charge series for every outer degree
    let Gκ : ℝ := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose
    have hGκpos : 0 < Gκ := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.1
    have hGκbound := (exists_layerJetCoefficient_gevrey_wide X C word κ).choose_spec.2
    have hpκ := layerProportion_pos X C word κ
    have hqre : (1 / 2 : ℝ) < (leadClock p.1).re := by
      have h1 : (leadClock p.1).re ≥ (leadClock x₀).re - ‖leadClock p.1 - leadClock x₀‖ := by
        have h := Complex.re_le_norm (leadClock x₀ - leadClock p.1)
        simp only [Complex.sub_re] at h
        have hnorm : ‖leadClock x₀ - leadClock p.1‖ = ‖leadClock p.1 - leadClock x₀‖ :=
          norm_sub_rev _ _
        linarith [h, hnorm]
      have h2 : (leadClock x₀).re > 2 := lt_of_le_of_lt hthr2' (by simpa using hqsec.1)
      have h3 : ‖leadClock p.1 - leadClock x₀‖ ≤ ηs :=
        le_trans (hclock_motion p.1 hx) hclock_mot
      linarith [hηs_half]
    have hΛ : (1 : ℝ) ≤ 2 * ‖leadClock p.1‖ := by
      have h := Complex.re_le_norm (leadClock p.1)
      linarith
    have hbox : layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1) ∈
        layerBoundedBox S (3 / 2 * B.amplitude) (3 / 2 * B.inputRadius) (3 / 2 * B.parameterRadius) :=
      layerBoundedBox_mono (by linarith [hμpos.le, B.amplitude_positive])
        (by linarith [hμpos.le, B.input_positive])
        (by linarith [hμpos.le, B.parameter_positive]) (hw_ball p.1 hx)
    have hsumm : ∀ ℓ ∈ Finset.range (κ + 1), Summable (fun d : ℕ =>
        analyticStepC (((layerProportion X C word κ : ℂ) *
            ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
          (leadClock p.1 ^ ℓ *
            (layerJetCoefficient C word X.coefficient κ ℓ d
              (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
              (leadClock p.1)⁻¹ ^ d))) := by
      intro ℓ hℓ
      set vk : ℂ := (layerProportion X C word κ : ℂ) * ((layerLeadCoeff A : ℂ) * leadPolSq p) with hvk
      have hv1 := (hvars p hp).1 κ hκ
      have hw0 : ∀ d : ℕ, 0 ≤ ‖analyticStepC (vk - d)‖ := fun d => norm_nonneg _
      have hw2 : ∀ d : ℕ, ‖analyticStepC (vk - d)‖ ≤ 2 := by
        intro d
        refine norm_analyticStepC_le ?_
        have him : (vk - d).im = vk.im := by simp
        rw [him]; rw [hvk]; exact hv1
      have hwdec : ∀ d : ℕ, vk.re ≤ (d : ℝ) →
          ‖analyticStepC (vk - d)‖ ≤ 2 * Real.exp (Real.sqrt 2 * Real.sinh (vk.re - d)) := by
        intro d hd
        refine norm_analyticStepC_le_of_re_nonpos ?_ ?_
        · have him : (vk - d).im = vk.im := by simp
          rw [him, hvk]; exact hv1
        · simp only [Complex.sub_re, Complex.natCast_re]
          linarith
      have hΛ' : (1 : ℝ) ≤ 2 * ‖leadClock p.1‖ := hΛ
      have hv_le : vk.re ≤ 9 / 8 * layerProportion X C word κ * (2 * ‖leadClock p.1‖) := by
        have h := (hvars p hp).2 κ hκ
        rw [hvk]
        have hpnn : (0 : ℝ) ≤ layerProportion X C word κ * ‖leadClock p.1‖ :=
          mul_nonneg hpκ.1.le (norm_nonneg _)
        linarith [h.2, hpnn]
      have hmaj := lead_majorant_summable Gκ (layerProportion X C word κ)
        (2 * ‖leadClock p.1‖) vk.re hGκpos hpκ.1 hpκ.2 hΛ' hv_le
        (fun d => ‖analyticStepC (vk - d)‖) hw0 hw2 hwdec
      refine Summable.of_norm_bounded (hmaj.mul_left (‖leadClock p.1‖ ^ ℓ)) (fun d => ?_)
      have hqne : (leadClock p.1) ≠ 0 := by
        intro h0
        have : ‖leadClock p.1‖ = 0 := by rw [h0]; simp
        linarith
      have htwo : (2 : ℝ) / (2 * ‖leadClock p.1‖) = ‖leadClock p.1‖⁻¹ := by
        field_simp
      have hcq := hGκbound κ le_rfl ℓ d
        (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) hbox
      have hcq' : ‖layerJetCoefficient C word X.coefficient κ ℓ d
          (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1))‖ ≤
          Gκ ^ (d + 1) * (d.factorial : ℝ) := hcq
      have hψ : analyticStepC (vk - d) = analyticStepC (((layerProportion X C word κ : ℂ) *
          ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) := by rw [hvk]
      rw [hψ, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv]
      calc ‖analyticStepC (vk - d)‖ * (‖leadClock p.1‖ ^ ℓ *
              (‖layerJetCoefficient C word X.coefficient κ ℓ d
                (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1))‖ *
                ‖leadClock p.1‖⁻¹ ^ d))
          ≤ ‖analyticStepC (vk - d)‖ * (‖leadClock p.1‖ ^ ℓ *
              ((Gκ ^ (d + 1) * (d.factorial : ℝ)) * ‖leadClock p.1‖⁻¹ ^ d)) := by
            gcongr
        _ = ‖leadClock p.1‖ ^ ℓ * (Gκ ^ (d + 1) * (d.factorial : ℝ) *
              (2 / (2 * ‖leadClock p.1‖)) ^ d * ‖analyticStepC (vk - d)‖) := by
            rw [htwo]; ring
    -- assemble the identity
    rw [hprefix, ← tsum_mul_left]
    have hstep : (∑' d : ℕ, Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
            flagScales (layerChartExtension A) p.1 (layerLeadNode A)) *
          (analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
            (layerPresentation X C word (layerChartData A) κ d).extract
              ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) p.1)) =
        ∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
          (Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
              flagScales (layerChartExtension A) p.1 (layerLeadNode A)) *
            (layerPresentation X C word (layerChartData A) κ d).extract
              ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) p.1) := by
      refine tsum_congr fun d => ?_
      ring
    rw [hstep]
    have hstep2 : (∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
          (Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
              flagScales (layerChartExtension A) p.1 (layerLeadNode A)) *
            (layerPresentation X C word (layerChartData A) κ d).extract
              ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ) p.1)) =
        ∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
          (Complex.exp (-(κ : ℂ) * leadClock p.1) *
            ∑ ℓ ∈ Finset.range (κ + 1), leadClock p.1 ^ ℓ *
              (layerJetCoefficient C word X.coefficient κ ℓ d
                (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
                (leadClock p.1)⁻¹ ^ d)) := by
      refine tsum_congr fun d => ?_
      rw [hchild d]
    rw [hstep2]
    have hstep3 : (∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
          (Complex.exp (-(κ : ℂ) * leadClock p.1) *
            ∑ ℓ ∈ Finset.range (κ + 1), leadClock p.1 ^ ℓ *
              (layerJetCoefficient C word X.coefficient κ ℓ d
                (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
                (leadClock p.1)⁻¹ ^ d))) =
        Complex.exp (-(κ : ℂ) * leadClock p.1) *
          ∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
            (∑ ℓ ∈ Finset.range (κ + 1), leadClock p.1 ^ ℓ *
              (layerJetCoefficient C word X.coefficient κ ℓ d
                (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
                (leadClock p.1)⁻¹ ^ d)) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun d => by ring
    rw [hstep3]
    have hstep4 : (∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
            (∑ ℓ ∈ Finset.range (κ + 1), leadClock p.1 ^ ℓ *
              (layerJetCoefficient C word X.coefficient κ ℓ d
                (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
                (leadClock p.1)⁻¹ ^ d))) =
        ∑' d : ℕ, ∑ ℓ ∈ Finset.range (κ + 1),
          analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
            (leadClock p.1 ^ ℓ *
              (layerJetCoefficient C word X.coefficient κ ℓ d
                (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
                (leadClock p.1)⁻¹ ^ d)) := by
      refine tsum_congr fun d => ?_
      rw [Finset.mul_sum]
    rw [hstep4]
    rw [Summable.tsum_finsetSum hsumm]
    have hsum_eq : (∑ ℓ ∈ Finset.range (κ + 1), ∑' d : ℕ,
          analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
            (leadClock p.1 ^ ℓ *
              (layerJetCoefficient C word X.coefficient κ ℓ d
                (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
                (leadClock p.1)⁻¹ ^ d))) =
        ∑ ℓ ∈ Finset.range (κ + 1), leadClock p.1 ^ ℓ *
          ∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
              ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
            layerJetCoefficient C word X.coefficient κ ℓ d
              (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
            (leadClock p.1)⁻¹ ^ d := by
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [← tsum_mul_left]
      exact tsum_congr fun d => by ring
    rw [hsum_eq]
  -- the polarised transition remainder on the bidisk
  set G : ComplexSpace (n + k) × ComplexSpace (n + k) → ℂ := fun p =>
      layerComplexJet Φ C word ((layerChartData A).point p.1) -
        ∑ κ ∈ Finset.range Kc,
          Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
            flagScales (layerChartExtension A) p.1 (layerLeadNode A)) *
            layerPolarizedPrefix X C word A ((layerLeadNode A).val + 1) hlt
              (layerLeadPrefix A κ) p with hGdef
  -- on the diagonal it is the transition function
  have hdiag : ∀ x ∈ Metric.ball x₀ ρ,
      layerTransitionFun X C A word t ((layerRequestPlan X C hC A word R').truncation t ht).terms x =
        G (x, star x) := by
    intro x hx
    have hxρ : ‖x - x₀‖ < ρ := by
      rw [Metric.mem_ball, dist_eq_norm] at hx
      exact hx
    have hpre : ∀ κ : ℕ, κ < Kc →
        layerPrefixValue X C word (layerChartData A) ((layerLeadNode A).val + 1) hlt
            (layerLeadPrefix A κ) x =
          layerPolarizedPrefix X C word A ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ)
            (x, star x) := by
      intro κ hκ
      exact (hbidfacts κ hκ).2 x (by
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_lt_of_le hxρ (hρ_le_ρfun κ hκ))
    rw [htrans x, hGdef]
    congr 1
    refine Finset.sum_congr rfl (fun κ hκ => ?_)
    rw [hpre κ (Finset.mem_range.mp hκ)]
  -- analyticity of the polarised remainder on the bidisk
  have hGana : AnalyticOnNhd ℂ G (Metric.ball (x₀, star x₀) ρ) := by
    rw [hGdef]
    intro p hp
    have hdist : ‖p.1 - x₀‖ < ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      simpa [dist_eq_norm] using hp.1
    have hpED : p.1 ∈ layerCentralDomain Φ Y2 := by
      refine ⟨hY2dom p.1 hdist, ?_, ?_⟩
      · exact (hsector_pts p.1 hdist).2
      · exact layerBoundedBox_mono (by linarith [hμpos.le, B.amplitude_positive])
          (by linarith [hμpos.le, B.input_positive])
          (by linarith [hμpos.le, B.parameter_positive]) (hw_ball p.1 hdist)
    have hcent : AnalyticAt ℂ (fun p : ComplexSpace (n + k) × ComplexSpace (n + k) =>
        layerComplexJet Φ C word ((layerChartData A).point p.1)) p := by
      refine ((analyticOnNhd_layerCentral Φ Y2 word) p.1 hpED).comp analyticAt_fst
    have hpre : ∀ κ ∈ Finset.range Kc, AnalyticAt ℂ
        (layerPolarizedPrefix X C word A ((layerLeadNode A).val + 1) hlt (layerLeadPrefix A κ)) p := by
      intro κ hκ
      exact (hbidfacts κ (Finset.mem_range.mp hκ)).1 p
        (Metric.ball_subset_ball (hρ_le_ρfun κ (Finset.mem_range.mp hκ)) hp)
    have hexp : ∀ κ : ℕ, AnalyticAt ℂ (fun p : ComplexSpace (n + k) × ComplexSpace (n + k) =>
        Complex.exp (-((layerLeadCoeff A * κ : ℝ) : ℂ) *
          flagScales (layerChartExtension A) p.1 (layerLeadNode A))) p := by
      intro κ
      have hsc : AnalyticAt ℂ (fun p : ComplexSpace (n + k) × ComplexSpace (n + k) =>
          flagScales (layerChartExtension A) p.1 (layerLeadNode A)) p :=
        ((analyticOnNhd_flagScales (layerBaseExtension D) (layerLeadNode A)) p.1
          (hY2dom p.1 hdist).1.1.1).comp analyticAt_fst
      exact (analyticAt_const.mul hsc).cexp
    refine hcent.sub ?_
    have hsum := Finset.analyticAt_sum (Finset.range Kc)
      (fun κ hκ => (hexp κ).mul (hpre κ hκ))
    refine hsum.congr (Filter.Eventually.of_forall (fun q => ?_))
    simp [Finset.sum_apply]
  -- the polynomial lower bound on the polarisation radius
  have hX1 : (1 : ℝ) ≤ (1 + r) ^ (2 * m + 4) := one_le_pow₀ (by linarith)
  have hmin : 1 / ρ ≤ 1 / ρb + 1 / ρm + 1 := by
    rw [hρ]
    exact lead_min_inv_le ρb ρm hρb_pos hρm_pos
  have hW2 : W ≤ 2 * (1 + r ^ 2) := by
    rw [hW]; nlinarith [hscale_norm, hr_nonneg]
  have hZ1 : 1 + Z0 ≤ 1 + r ^ 2 := by linarith [hscale_norm]
  obtain ⟨κ₀, hκ₀mem, hκ₀eq⟩ := Finset.exists_mem_eq_inf'
    (s := Finset.range Kc) hne ρfun
  have hbnd : 1 / ρb ≤ Cb * (1 + r) ^ (2 * m + 4) := by
    have hρbval : ρb = ρfun κ₀ := by rw [hρb]; exact hκ₀eq
    rw [hρbval, hρfun]
    have hC0 : 1 ≤ C₀κ κ₀ := (hbidκ κ₀).1
    have hε0 : 0 < ε₀κ κ₀ := (hbidκ κ₀).2.1
    have hstep := lead_inv_rho_term (C := C₀κ κ₀) (W := W) (Z0 := Z0) (ε := ε₀κ κ₀)
      (r := r) m hC0 (by linarith) hε0 hW2 hZ1 hZ0pos.le hr_nonneg
    have hCb' : C₀κ κ₀ ^ (m + 1) * 2 ^ (m + 1) / ε₀κ κ₀ ≤ Cb := hCb_ge κ₀ hκ₀mem
    exact hstep.trans (mul_le_mul_of_nonneg_right hCb' (by positivity))
  have hmnd : 1 / ρm ≤ Cm * (1 + r) ^ (2 * m + 4) := by
    have hstep := lead_inv_rho_term (C := C₀m) (W := W) (Z0 := 0) (ε := εmot)
      (r := r) m (by linarith) (by linarith) hεmot_pos hW2 (by nlinarith [sq_nonneg r]) (le_refl 0) hr_nonneg
    have hstep' : 1 / ρm ≤ (C₀m ^ (m + 1) * 2 ^ (m + 1) / εmot) * (1 + r) ^ (2 * m + 4) := by
      have hexp : 2 * (m + 2) = 2 * m + 4 := by ring
      rw [hexp] at hstep
      rw [hρm]
      simpa only [mul_one, add_zero] using hstep
    have hCm' : C₀m ^ (m + 1) * 2 ^ (m + 1) / εmot ≤ Cm := by
      rw [hCm]; linarith
    exact hstep'.trans (mul_le_mul_of_nonneg_right hCm' (by positivity))
  have hρC : 1 / ρ ≤ Cρ * (1 + r) ^ (2 * m + 4) := by
    have hCm0 : C₀m ^ (m + 1) * 2 ^ (m + 1) / εmot ≤ Cm := by
      rw [hCm]; linarith
    have h1 : 1 / ρb + 1 / ρm + 1 ≤
        Cb * (1 + r) ^ (2 * m + 4) + Cm * (1 + r) ^ (2 * m + 4) + (1 + r) ^ (2 * m + 4) := by
      linarith [hbnd, hmnd, hX1]
    have h2 : Cb * (1 + r) ^ (2 * m + 4) + Cm * (1 + r) ^ (2 * m + 4) + (1 + r) ^ (2 * m + 4) =
        (Cb + Cm + 1) * (1 + r) ^ (2 * m + 4) := by ring
    rw [hCρ]
    linarith [hmin, h1, h2]
  -- the value of the polarised remainder in the soft-bound form
  have hGval : ∀ p : ComplexSpace (n + k) × ComplexSpace (n + k),
      p ∈ Metric.ball (x₀, star x₀) ρ →
      G p = layerComplexJet Φ C word ((layerChartData A).point p.1) -
        ∑ κ ∈ Finset.range Kc,
          Complex.exp (-(κ : ℂ) * leadClock p.1) *
            ∑ ℓ ∈ Finset.range (κ + 1), leadClock p.1 ^ ℓ *
              ∑' d : ℕ, analyticStepC (((layerProportion X C word κ : ℂ) *
                  ((layerLeadCoeff A : ℂ) * leadPolSq p)) - d) *
                layerJetCoefficient C word X.coefficient κ ℓ d
                  (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) *
                (leadClock p.1)⁻¹ ^ d := by
    intro p hp
    rw [hGdef]
    refine congrArg (fun s => layerComplexJet Φ C word ((layerChartData A).point p.1) - s) ?_
    exact Finset.sum_congr rfl (fun κ hκ => by
      rw [hterm p hp κ (Finset.mem_range.mp hκ)])
  set Mfun : ℝ := C₀s * ((Cpoly * (1 + r ^ 2)) ^ Np *
      Real.exp (-(Kc * (α * r - Kclk - ηs))) + Real.exp (-(c₀s * (Mgeo * r - ηs)))) with hMfun
  have hGbound : ∀ p ∈ Metric.ball (x₀, star x₀) ρ, ‖G p‖ ≤ Mfun := by
    intro p hp
    rw [hGval p hp]
    have hx : ‖p.1 - x₀‖ < ρ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
      simpa [dist_eq_norm] using hp.1
    have hv := hvars p hp
    have hbound := hsoft (leadClock p.1) (hsector_pts p.1 hx).1
      (layerBoundedPointAt (layerChartData A) (complexOrdinaryPart p.1)) (hw_ball p.1 hx)
      (fun κ => (layerProportion X C word κ : ℂ) * ((layerLeadCoeff A : ℂ) * leadPolSq p))
      hv.1 hv.2
    refine hbound.trans ?_
    have hqb := hq_bounds p.1 hx
    have hmot : ‖leadClock p.1 - leadClock x₀‖ ≤ ηs :=
      le_trans (hclock_motion p.1 hx) hclock_mot
    have hReq : α * r - Kclk - ηs ≤ (leadClock p.1).re := by
      have h2 : α * r - Kclk ≤ (leadClock x₀).re := by
        rw [hα, hBm]
        exact hqre
      have h1 : (leadClock x₀).re - ‖leadClock p.1 - leadClock x₀‖ ≤ (leadClock p.1).re := by
        have h := Complex.re_le_norm (leadClock x₀ - leadClock p.1)
        simp only [Complex.sub_re] at h
        have hnorm : ‖leadClock x₀ - leadClock p.1‖ = ‖leadClock p.1 - leadClock x₀‖ :=
          norm_sub_rev _ _
        linarith [h, hnorm]
      linarith
    have hNq : Mgeo * r - ηs ≤ ‖leadClock p.1‖ := by
      have h := norm_sub_norm_le (leadClock x₀) (leadClock x₀ - leadClock p.1)
      have he : ‖leadClock x₀ - leadClock p.1‖ = ‖leadClock p.1 - leadClock x₀‖ :=
        norm_sub_rev _ _
      have he2 : leadClock x₀ - (leadClock x₀ - leadClock p.1) = leadClock p.1 := by ring
      rw [he2, he] at h
      linarith [hqnorm, hmot]
    have hpow : (1 + ‖leadClock p.1‖) ^ C₀s ≤ (Cpoly * (1 + r ^ 2)) ^ Np := by
      have hbase : 1 + ‖leadClock p.1‖ ≤ Cpoly * (1 + r ^ 2) := by
        have h1 : ‖leadClock p.1‖ ≤ (25 / 16) * layerLeadCoeff A * r ^ 2 := by
          have h := hqb.2
          nlinarith [h, hscale_norm, hA₀.le]
        have hmul : (25 / 16) * layerLeadCoeff A * r ^ 2 ≤ Cpoly * r ^ 2 :=
          mul_le_mul_of_nonneg_right hCpA (sq_nonneg r)
        nlinarith [h1, hmul, hCpoly1]
      have hb1 : (0 : ℝ) ≤ 1 + ‖leadClock p.1‖ := by positivity
      have hb2 : (1 : ℝ) ≤ Cpoly * (1 + r ^ 2) := by nlinarith [hCpoly1, sq_nonneg r]
      have hstep1 : (1 + ‖leadClock p.1‖) ^ C₀s ≤ (Cpoly * (1 + r ^ 2)) ^ C₀s :=
        Real.rpow_le_rpow hb1 hbase hC₀s
      have hstep2 : (Cpoly * (1 + r ^ 2)) ^ C₀s ≤ (Cpoly * (1 + r ^ 2)) ^ Np := by
        have h := Real.rpow_le_rpow_of_exponent_le hb2 hNp_ge
        rwa [Real.rpow_natCast] at h
      exact hstep1.trans hstep2
    have hexp1 : ‖Complex.exp (-(leadClock p.1))‖ ^ Kc ≤
        Real.exp (-(Kc * (α * r - Kclk - ηs))) := by
      rw [Complex.norm_exp]
      simp only [Complex.neg_re]
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have hKc0 : (0 : ℝ) ≤ Kc := by exact_mod_cast hKcpos.le
      have hmul := mul_le_mul_of_nonneg_left hReq hKc0
      linarith [hmul]
    have hexp2 : Real.exp (-(c₀s * ‖leadClock p.1‖)) ≤
        Real.exp (-(c₀s * (Mgeo * r - ηs))) :=
      Real.exp_le_exp.mpr (by nlinarith [hNq])
    rw [hMfun]
    have hB1 : (1 + ‖leadClock p.1‖) ^ C₀s * ‖Complex.exp (-(leadClock p.1))‖ ^ Kc ≤
        (Cpoly * (1 + r ^ 2)) ^ Np * Real.exp (-(Kc * (α * r - Kclk - ηs))) :=
      mul_le_mul hpow hexp1 (by positivity) (by positivity)
    have hsum : (1 + ‖leadClock p.1‖) ^ C₀s * ‖Complex.exp (-(leadClock p.1))‖ ^ Kc +
        Real.exp (-(c₀s * ‖leadClock p.1‖)) ≤
        (Cpoly * (1 + r ^ 2)) ^ Np * Real.exp (-(Kc * (α * r - Kclk - ηs))) +
          Real.exp (-(c₀s * (Mgeo * r - ηs))) := add_le_add hB1 hexp2
    exact mul_le_mul_of_nonneg_left hsum hC₀s
  set N : ℕ := word'.length with hN
  have hN_le : N ≤ Nmax := by
    rw [hNmax]
    exact Finset.le_sup hword
  set δ : ℝ := ρ / ((N : ℝ) + 1) with hδ
  have hδ_pos : 0 < δ := by
    rw [hδ]
    exact div_pos hρ_pos (by positivity)
  have hNδ_lt : (word'.length : ℝ) * δ < ρ := by
    rw [hδ]
    have he : (word'.length : ℝ) * (ρ / ((N : ℝ) + 1)) = ((N : ℝ) / ((N : ℝ) + 1)) * ρ := by
      rw [hN]; ring
    rw [he]
    have hfrac : (N : ℝ) / ((N : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hmul : ((N : ℝ) / ((N : ℝ) + 1)) * ρ < 1 * ρ :=
      mul_lt_mul_of_pos_right hfrac hρ_pos
    rwa [one_mul] at hmul
  have hpol := complexIndependentJet_bound_of_polarization
    (f := layerTransitionFun X C A word t ((layerRequestPlan X C hC A word R').truncation t ht).terms)
    (G := G) (x₀ := x₀) (R := ρ) (M := Mfun)
    hGana hdiag hGbound word' hδ_pos hNδ_lt
  have hδ_rw : 2 / δ = 2 / (ρ / ((N : ℝ) + 1)) := by rw [hδ]
  rw [hδ_rw, ← hN] at hpol
  have hMfun_nonneg : 0 ≤ Mfun := by
    rw [hMfun]
    positivity
  have hCρ_ge1 : 1 ≤ Cρ := by
    rw [hCρ]
    have hCb0 : 0 ≤ Cb := by
      have hmem : 0 ∈ Finset.range Kc := Finset.mem_range.mpr hKcpos
      have hge := hCb_ge 0 hmem
      have hC0 : 0 ≤ C₀κ 0 := by have := (hbidκ 0).1; linarith
      have hε0 : 0 < ε₀κ 0 := (hbidκ 0).2.1
      have hpos : (0 : ℝ) ≤ (C₀κ 0) ^ (m + 1) * 2 ^ (m + 1) / ε₀κ 0 :=
        div_nonneg (mul_nonneg (pow_nonneg hC0 _) (by positivity)) hε0.le
      linarith
    have hCm0 : 0 ≤ Cm := by
      rw [hCm]
      have : (0 : ℝ) ≤ (C₀m) ^ (m + 1) * 2 ^ (m + 1) / εmot := by positivity
      linarith
    linarith
  have hpow_bound := lead_inv_delta_pow_bound N Nmax m ρ Cρ r
    hN_le hρ_pos hCρ_ge1 hr_nonneg hρC
  have hMfun_bracket := lead_poly_exp_bracket C₀s Cpoly r Np Kc α Kclk ηs c₀s Mgeo
    hC₀s (by linarith [hCpoly1]) hr_nonneg
  have hbracket_eq : (C₀s * Cpoly ^ Np * Real.exp ((Kc : ℝ) * (Kclk + ηs))) *
        ((1 + r) ^ (2 * Np) * Real.exp (-((Kc : ℝ) * α * r))) +
      (C₀s * Real.exp (c₀s * ηs)) * Real.exp (-(c₀s * Mgeo * r)) =
      A₁ * ((1 + r) ^ (2 * Np) * Real.exp (-(Kc * α * r))) +
        A₂ * Real.exp (-(c₀s * Mgeo * r)) := by
    rw [hA₁, hA₂]
  rw [hbracket_eq] at hMfun_bracket
  have hKabs_applied := hKabs r hr_nonneg
  have hmul_bracket : Mfun * (1 + r) ^ (Nmax * (2 * m + 4)) ≤
      Kabs * Real.exp (-(t.budget * r)) := by
    calc Mfun * (1 + r) ^ (Nmax * (2 * m + 4))
        ≤ (A₁ * ((1 + r) ^ (2 * Np) * Real.exp (-(Kc * α * r))) +
            A₂ * Real.exp (-(c₀s * Mgeo * r))) * (1 + r) ^ (Nmax * (2 * m + 4)) :=
          mul_le_mul_of_nonneg_right hMfun_bracket (by positivity)
      _ ≤ Kabs * Real.exp (-(t.budget * r)) := hKabs_applied
  have h1r_nonneg : (0 : ℝ) ≤ (2 * ((Nmax : ℝ) + 1)) ^ Nmax * Cρ ^ Nmax := by positivity
  have hstep1 : Mfun * (2 / (ρ / ((N : ℝ) + 1))) ^ N ≤
      Mfun * ((2 * ((Nmax : ℝ) + 1)) ^ Nmax * Cρ ^ Nmax * (1 + r) ^ (Nmax * (2 * m + 4))) :=
    mul_le_mul_of_nonneg_left hpow_bound hMfun_nonneg
  have hstep2 : Mfun * ((2 * ((Nmax : ℝ) + 1)) ^ Nmax * Cρ ^ Nmax * (1 + r) ^ (Nmax * (2 * m + 4))) =
      ((2 * ((Nmax : ℝ) + 1)) ^ Nmax * Cρ ^ Nmax) * (Mfun * (1 + r) ^ (Nmax * (2 * m + 4))) := by ring
  have hstep3 : ((2 * ((Nmax : ℝ) + 1)) ^ Nmax * Cρ ^ Nmax) * (Mfun * (1 + r) ^ (Nmax * (2 * m + 4))) ≤
      ((2 * ((Nmax : ℝ) + 1)) ^ Nmax * Cρ ^ Nmax) * (Kabs * Real.exp (-(t.budget * r))) :=
    mul_le_mul_of_nonneg_left hmul_bracket h1r_nonneg
  have hstep4 : ((2 * ((Nmax : ℝ) + 1)) ^ Nmax * Cρ ^ Nmax) * (Kabs * Real.exp (-(t.budget * r))) =
      K0final * Real.exp (-t.budget * r) := by
    rw [hK0]
    have he : -(t.budget * r) = -t.budget * r := by ring
    rw [he]
    ring
  have hjet_le : ‖complexIndependentJet word'
      (layerTransitionFun X C A word t ((layerRequestPlan X C hC A word R').truncation t ht).terms)
      x₀‖ ≤
      K0final * Real.exp (-t.budget * r) := by
    linarith [hpol, hstep1, hstep2, hstep3, hstep4]
  have hfinal : K0final * Real.exp (-t.budget * r) ≤ K * Real.exp (-t.budget * r) :=
    mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
  have hcomb : ‖complexIndependentJet word'
      (layerTransitionFun X C A word t ((layerRequestPlan X C hC A word R').truncation t ht).terms)
      x₀‖ ≤ K * Real.exp (-t.budget * r) := hjet_le.trans hfinal
  exact hcomb


end Hilbert16.OneRateLayers
