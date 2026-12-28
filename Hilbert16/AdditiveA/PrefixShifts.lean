import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.BinWindowRatio
import Hilbert16.AdditiveA.Pending.PrefixRatioMarginOpen
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.ExtractDomainOpen
import Hilbert16.OneRateLayers.Pending.FlagTransition
import Hilbert16.Retest.PrefixSupport
/-!
# Prefix data of an additive charge dispersal: domains, values and shifts

The second part of the prefix construction (the first is `PrefixShiftsBase.lean`): the prefix
domains of the bands, the prefix values, their smoothness and independence, the raw functions, the
side weights and the retained child exponents.
Source: `06-additive.tex:1209–1300,1420–1430`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Pointwise

section PrefixConstruction

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The inner-clock threshold of the margin room on the bands `j ≤ l` of a primary inner
clock: above the threshold of the charge data by one, and large against the inverse angle, so that a
disc of radius `1/2` about an inner clock of `additiveInnerRoom (additiveInnerMargin X) (X.angle / 2)`
lies in the inner room of the charge data with angle `3/4` of its angle.
Source: `06-additive.tex:1279–1312,1370–1384`. -/
def additiveInnerMargin (X : AdditiveChargeData K model) : ℝ :=
  max (X.threshold + 1) (4 / X.angle + 2)

def additivePrefixDomain (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (sign : Bool) (j : ℕ) : Set (ComplexSpace (n + k)) :=
  let P := additiveGeomPresentation hmodel X G
  let i := additiveOuterLeadNode hmodel G
  let s := flagFirstIndex (F.coefficient i)
  match G.clockExpression 0 with
  | .ordinary _ =>
      if j ≤ s then
        P.extractDomain j ∩
          {x | ‖chartClock0Val G x‖ < (1 / 2) * Real.exp (outerLeadLog hmodel G x).re ∧
            additiveRatioMargin hmodel X G j x}
      else P.extractDomain j
  | .primary r0 =>
      let l := primaryLead (G.primary r0)
      let r := flagFirstIndex (F.coefficient i - F.coefficient l)
      if j ≤ min l.val r then
        P.extractDomain j ∩
          {x | chartClock0Val G x ∈ additiveInnerRoom X.threshold X.angle sign ∧
            chartClock0Val G x ∈ additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign ∧
            ‖chartClock0Val G x‖ < (1 / 2) * Real.exp (outerLeadLog hmodel G x).re ∧
            additiveRatioMargin hmodel X G j x}
      else if j ≤ l.val then
        P.extractDomain j ∩ {x | chartClock0Val G x ∈ additiveInnerRoom X.threshold X.angle sign ∧
          chartClock0Val G x ∈ additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign}
      else P.extractDomain j

theorem isOpen_additiveInnerRoom_local (threshold angle : ℝ) (sign : Bool) :
    IsOpen (additiveInnerRoom threshold angle sign) := by
  have h1 : IsOpen {q : ℂ | threshold < q.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {q : ℂ | -(angle * q.re) < (if sign then q.im else -q.im)} := by
    cases sign
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im.neg
    · exact isOpen_lt (continuous_const.mul Complex.continuous_re).neg Complex.continuous_im
  exact h1.inter h2

theorem isOpen_additivePrefixDomain (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (sign : Bool) (j : ℕ) :
    IsOpen (additivePrefixDomain hmodel X G sign j) := by
  let P := additiveGeomPresentation hmodel X G
  let E := additiveChartExtension G
  have hP : IsOpen (P.extractDomain j) := P.isOpen_extractDomain j
  have hsubY : P.extractDomain j ⊆ complexOrdinaryPart ⁻¹' (additiveChartData G).ordinaryDomain :=
    fun x hx => (additiveGeomOrdDomain_subset_target X G hx.1).1.1
  have hc0 : ContinuousOn (chartClock0Val G) (P.extractDomain j) := fun x hx =>
    (analyticAt_chartClock0Val G (hsubY hx)).continuousAt.continuousWithinAt
  have hout : ContinuousOn (fun x => (1 / 2) * Real.exp (outerLeadLog hmodel G x).re)
      (P.extractDomain j) := by
    intro x hx
    have hE : complexOrdinaryPart x ∈ E.domain := (hsubY hx).1.1.1
    have han : AnalyticAt ℂ (outerLeadLog hmodel G) x :=
      analyticAt_const.add (analyticAt_nodeScaleLog E _ hE)
    exact (continuous_const.continuousAt.mul
      (Real.continuous_exp.continuousAt.comp
        (Complex.continuous_re.continuousAt.comp han.continuousAt))).continuousWithinAt
  let CmpSet : Set (ComplexSpace (n + k)) :=
    P.extractDomain j ∩
      (fun x => (1 / 2) * Real.exp (outerLeadLog hmodel G x).re - ‖chartClock0Val G x‖) ⁻¹' Ioi 0
  have hcmp : IsOpen CmpSet :=
    (hout.sub (continuous_norm.comp_continuousOn hc0)).isOpen_inter_preimage hP isOpen_Ioi
  let InnerSet : Set (ComplexSpace (n + k)) :=
    P.extractDomain j ∩ chartClock0Val G ⁻¹' additiveInnerRoom X.threshold X.angle sign
  have hinner : IsOpen InnerSet :=
    hc0.isOpen_inter_preimage hP (isOpen_additiveInnerRoom_local X.threshold X.angle sign)
  let MarginSet : Set (ComplexSpace (n + k)) :=
    P.extractDomain j ∩
      chartClock0Val G ⁻¹' additiveInnerRoom (additiveInnerMargin X) (X.angle / 2) sign
  have hmargin : IsOpen MarginSet :=
    hc0.isOpen_inter_preimage hP
      (isOpen_additiveInnerRoom_local (additiveInnerMargin X) (X.angle / 2) sign)
  have hratio : IsOpen (P.extractDomain j ∩ {x | additiveRatioMargin hmodel X G j x}) :=
    isOpen_extractDomain_inter_ratioMargin hmodel X G j
  unfold additivePrefixDomain
  dsimp only
  cases G.clockExpression 0 with
  | ordinary _ =>
      split_ifs
      · convert hcmp.inter hratio using 1
        ext x
        simp only [CmpSet, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, sub_pos,
          Set.mem_setOf_eq]
        exact ⟨fun hx => ⟨⟨hx.1, hx.2.1⟩, ⟨hx.1, hx.2.2⟩⟩,
          fun hx => ⟨hx.1.1, hx.1.2, hx.2.2⟩⟩
      · exact hP
  | primary r0 =>
      dsimp only
      split_ifs
      · convert ((hinner.inter hmargin).inter hcmp).inter hratio using 1
        ext x
        simp only [InnerSet, MarginSet, CmpSet, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
          sub_pos, Set.mem_setOf_eq]
        exact ⟨fun hx => ⟨⟨⟨⟨hx.1, hx.2.1⟩, ⟨hx.1, hx.2.2.1⟩⟩, ⟨hx.1, hx.2.2.2.1⟩⟩,
            ⟨hx.1, hx.2.2.2.2⟩⟩,
          fun hx => ⟨hx.1.1.1.1, hx.1.1.1.2, hx.1.1.2.2, hx.1.2.2, hx.2.2⟩⟩
      · convert hinner.inter hmargin using 1
        ext x
        simp only [InnerSet, MarginSet, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun hx => ⟨⟨hx.1, hx.2.1⟩, ⟨hx.1, hx.2.2⟩⟩,
          fun hx => ⟨hx.1.1, hx.1.2, hx.2.2⟩⟩
      · exact hP

/-! ### Bandwise analytic kernels and prefix value -/

def unitLogFactorQ (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ :=
  (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
    (additiveChartExtension G).background y.2 (additiveOuterLeadNode hmodel G) +
    Complex.log (1 + additiveThetaQ hmodel G y)

def unitLogFactorInner (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ :=
  let P0 := G.primary r0
  let l := primaryLead P0
  (Real.log (P0.coefficient l) : ℂ) +
    (additiveChartExtension G).background y.2 l +
    Complex.log (1 + additiveThetaInner G y)

def invClockQ (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ :=
  (y.1 (slotHQ m)) ^ X.denominator * (1 + additiveThetaQ hmodel G y)⁻¹

def invClockInner (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ :=
  (y.1 (slotHq m)) ^ X.denominator * (1 + additiveThetaInner G y)⁻¹

def largePrefactorUnit (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount)
    (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ :=
  let d : ℝ := (X.denominator : ℝ)
  unitPower ((π.1 : ℝ) / d) (additiveThetaInner G y) *
    unitPower ((π.2.1 : ℝ) / d) (additiveThetaQ hmodel G y) *
    unitLogFactorInner G r0 y ^ uExp *
    unitLogFactorQ hmodel G y ^ vExp

def boundedPrefactorUnit (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (bpow : ℤ) (vExp : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ :=
  let d : ℝ := (X.denominator : ℝ)
  unitPower ((bpow : ℝ) / d) (additiveThetaQ hmodel G y) *
    unitLogFactorQ hmodel G y ^ vExp

def boundedFringePrefactorUnit (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (π : ℤ × ℤ × ℕ × ℕ) (vExp : ℕ)
    (y : (Fin (5 + 6 * m) → ℂ) × ComplexSpace n) : ℂ :=
  let d : ℝ := (X.denominator : ℝ)
  let qv := chartClock0Ord G y.2
  chargePower X.denominator π.1 qv *
    Complex.log qv ^ π.2.2.1 *
    unitPower ((π.2.1 : ℝ) / d) (additiveThetaQ hmodel G y) *
    unitLogFactorQ hmodel G y ^ vExp

def additivePrefixValue (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool)
    (j : ℕ) (hj : j ≤ m) (α : Space j) : ComplexSpace (n + k) → ℂ := by
  classical
  let E := additiveChartExtension G
  let P := additiveGeomPresentation hmodel X G
  let i := additiveOuterLeadNode hmodel G
  let s := flagFirstIndex (F.coefficient i)
  let n' := additiveCharge hmodel G α
  exact match G.clockExpression 0 with
  | .ordinary _ =>
      if j ≤ s then
        fun x =>
          ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
            ∑ π ∈ X.prefactors word sign n',
              ∑ δ : Fin π.2.2.2 → Option (Fin m),
                let νp := boundedPrefactorShift hmodel X G n' π.2.1 δ
                let α' := α - restrictSpacePrefix j hj νp
                flagShiftFrom E j νp x *
                  boundedPrefactorOrd hmodel X G n' π.2.1 δ (complexOrdinaryPart x) *
                  paramExtract P
                    (fun y => boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ)
                        (y.1, y.2.2) *
                      ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                        X.fringe word sign n' π jQ (binAnchor p) (chartClock0Ord G y.2.2)
                          (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                          invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
                    (fun _ => 0) j hj α' x
      else
        fun x =>
          ∑ π ∈ X.boundedPrefactors word sign n',
            ∑ δ : Fin π.2 → Option (Fin m),
              let νp := boundedPrefactorShift hmodel X G n' π.1 δ
              let α' := α - restrictSpacePrefix j hj νp
              let B := matchesBoundAux P j hj α' j + 1
              flagShiftFrom E j νp x *
                boundedPrefactorOrd hmodel X G n' π.1 δ (complexOrdinaryPart x) *
                paramExtract P
                  (fun y => boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ)
                      (y.1, y.2.2) *
                    ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
                      X.boundedFormal word sign n' π ![κ0, κ1] (chartClock0Ord G y.2.2)
                        (chartBoundedOrd G y.2.2) *
                        (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ))
                          (additiveThetaQ hmodel G (y.1, y.2.2))) ^ κ0 *
                        (additiveSmallArgs hmodel X G (y.1, y.2.2) 2) ^ κ1)
                  (fun _ => 0) j hj α' x
  | .primary r0 =>
      let l := primaryLead (G.primary r0)
      let sl := flagFirstIndex (F.coefficient l)
      let r := flagFirstIndex (F.coefficient i - F.coefficient l)
      if j ≤ min l.val r then
        fun x =>
          ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
            ∑ π ∈ X.prefactors word sign n',
              ∑ γ : Fin π.2.2.1 → Option (Fin m),
                ∑ δ : Fin π.2.2.2 → Option (Fin m),
                  let νp := largePrefactorShift hmodel X G r0 n' π γ δ
                  let α' := α - restrictSpacePrefix j hj νp
                  flagShiftFrom E j νp x *
                    largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
                    paramExtract P
                      (fun y => largePrefactorUnit hmodel X G r0 π
                          (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                        ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                          X.fringe word sign n' π jQ (binAnchor p) y.2.1
                            (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                            invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
                      (chartClock0Val G) j hj α' x
      else if l.val < j ∧ j ≤ s then
        fun x =>
          ∑ᶠ p : ℤ, (binBump (16 * (outerLeadLog hmodel G x).re - p) : ℂ) *
            ∑ᶠ p' : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p') : ℂ) *
              ∑ π ∈ X.prefactors word sign n',
                ∑ γ : Fin π.2.2.1 → Option (Fin m),
                  ∑ δ : Fin π.2.2.2 → Option (Fin m),
                    let νp := largePrefactorShift hmodel X G r0 n' π γ δ
                    let α' := α - restrictSpacePrefix j hj νp
                    flagShiftFrom E j νp x *
                      largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
                      paramExtract P
                        (fun y => largePrefactorUnit hmodel X G r0 π
                            (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                          ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                            ∑ jq ∈ Finset.range (binOrderInner X word sign n' p'),
                              chargeSeries
                                (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
                                (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
                                invClockQ hmodel X G (y.1, y.2.2) ^ jQ *
                                invClockInner X G (y.1, y.2.2) ^ jq)
                        (fun _ => 0) j hj α' x
      else if j ≤ l.val then
        fun x =>
          ∑ π ∈ X.prefactors word sign n',
            ∑ γ : Fin π.2.2.1 → Option (Fin m),
              ∑ δ : Fin π.2.2.2 → Option (Fin m),
                let νp := largePrefactorShift hmodel X G r0 n' π γ δ
                let α' := α - restrictSpacePrefix j hj νp
                let B := matchesBoundAux P j hj α' j + 1
                flagShiftFrom E j νp x *
                  largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
                  paramExtract P
                    (fun y => largePrefactorUnit hmodel X G r0 π
                        (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                      ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
                        X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
                          (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)))
                          (chartBoundedOrd G y.2.2) *
                          (additiveSmallArgs hmodel X G (y.1, y.2.2) 0) ^ κ0 *
                          (additiveSmallArgs hmodel X G (y.1, y.2.2) 1) ^ κ1 *
                          invClockQ hmodel X G (y.1, y.2.2) ^ jQ)
                    (chartClock0Val G) j hj α' x
      else if j ≤ sl then
        fun x =>
          ∑ᶠ p' : ℤ, (binBump (16 * (innerLeadLog G r0 x).re - p') : ℂ) *
            ∑ π ∈ X.prefactors word sign n',
              ∑ γ : Fin π.2.2.1 → Option (Fin m),
                ∑ δ : Fin π.2.2.2 → Option (Fin m),
                  let νp := largePrefactorShift hmodel X G r0 n' π γ δ
                  let α' := α - restrictSpacePrefix j hj νp
                  let B := matchesBoundAux P j hj α' j + 1
                  flagShiftFrom E j νp x *
                    largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
                    paramExtract P
                      (fun y => largePrefactorUnit hmodel X G r0 π
                          (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                        ∑ jQ ∈ Finset.range B,
                          ∑ jq ∈ Finset.range (binOrderInner X word sign n' p'),
                            chargeSeries
                              (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
                              (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
                              invClockQ hmodel X G (y.1, y.2.2) ^ jQ *
                              invClockInner X G (y.1, y.2.2) ^ jq)
                      (fun _ => 0) j hj α' x
      else
        fun x =>
          ∑ π ∈ X.prefactors word sign n',
            ∑ γ : Fin π.2.2.1 → Option (Fin m),
              ∑ δ : Fin π.2.2.2 → Option (Fin m),
                let νp := largePrefactorShift hmodel X G r0 n' π γ δ
                let α' := α - restrictSpacePrefix j hj νp
                let B := matchesBoundAux P j hj α' j + 1
                flagShiftFrom E j νp x *
                  largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x) *
                  paramExtract P
                    (fun y => largePrefactorUnit hmodel X G r0 π
                        (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                      ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
                        chargeSeries
                          (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
                          (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
                          invClockQ hmodel X G (y.1, y.2.2) ^ jQ *
                          invClockInner X G (y.1, y.2.2) ^ jq)
                    (fun _ => 0) j hj α' x

/-! ### Smoothness and free-input independence of prefix raw functions -/

theorem analyticAt_largePrefactorUnit (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        largePrefactorUnit hmodel X G r0 π uExp vExp (z.1, z.2.2)) y := by
  let E := additiveChartExtension G
  have hE : y.2.2 ∈ E.domain := (additiveGeomOrdDomain_subset_target X G hy.1).1.1.1.1.1
  have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaQ hmodel X G hy.1)
  have haθq := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaInner X G hy.1)
  have hlogQ : AnalyticAt ℂ (fun z => Complex.log (1 + additiveThetaQ hmodel G (z.1, z.2.2))) y :=
    (analyticAt_const.add haθQ).clog
      (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))
  have hlogq : AnalyticAt ℂ (fun z => Complex.log (1 + additiveThetaInner G (z.1, z.2.2))) y :=
    (analyticAt_const.add haθq).clog
      (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.2.1 (by norm_num)))
  have hbg (u : Fin m) :
      AnalyticAt ℂ (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => E.background z.2.2 u) y :=
    analyticAt_comp_of (analyticAt_proj22_local y) (E.background_analytic u _ hE)
  unfold largePrefactorUnit unitPower unitLogFactorInner unitLogFactorQ
  exact ((((analyticAt_const.mul hlogq).cexp).mul ((analyticAt_const.mul hlogQ).cexp)).mul
    (((analyticAt_const.add (hbg _)).add hlogq).pow uExp)).mul
    (((analyticAt_const.add (hbg _)).add hlogQ).pow vExp)

theorem analyticAt_invClockQ (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        invClockQ hmodel X G (z.1, z.2.2)) y := by
  have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaQ hmodel X G hy.1)
  have hne : 1 + additiveThetaQ hmodel G (y.1, y.2.2) ≠ 0 :=
    Complex.slitPlane_ne_zero
      (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))
  have hslot : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.1 (slotHQ m)) y :=
    analyticAt_comp_of (analyticAt_fst (p := y))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ)
        (slotHQ m)).analyticAt y.1)
  exact (hslot.pow X.denominator).mul ((analyticAt_const.add haθQ).inv hne)

theorem analyticAt_invClockInner (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    {y : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n)}
    (hy : (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G) :
    AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) =>
        invClockInner X G (z.1, z.2.2)) y := by
  have haθq := analyticAt_comp_of (analyticAt_proj1_22_local y)
    (analyticAt_additiveThetaInner X G hy.1)
  have hne : 1 + additiveThetaInner G (y.1, y.2.2) ≠ 0 :=
    Complex.slitPlane_ne_zero
      (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.2.1 (by norm_num)))
  have hslot : AnalyticAt ℂ
      (fun z : (Fin (5 + 6 * m) → ℂ) × (ℂ × ComplexSpace n) => z.1 (slotHq m)) y :=
    analyticAt_comp_of (analyticAt_fst (p := y))
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ)
        (slotHq m)).analyticAt y.1)
  exact (hslot.pow X.denominator).mul ((analyticAt_const.add haθq).inv hne)

theorem geomRoom_subset_wideRoom (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    additiveGeomRoom hmodel X G ⊆ additiveGeomWideRoom hmodel X G := by
  intro y hy
  refine ⟨hy.1, lt_trans hy.2.1 (by norm_num), lt_trans hy.2.2.1 (by norm_num), ?_⟩
  have hrad := X.radius_positive
  exact Metric.ball_subset_ball (by linarith) hy.2.2.2

theorem norm_lt_binAnchor_of_window {L0 Lx : ℝ} {q : ℂ} {p : ℤ}
    (hq : ‖q‖ < (1 / 2) * Real.exp Lx)
    (hwin : |(16 * Lx) - (16 * L0)| < 1 / 2)
    (hp : p ∈ Finset.Icc (⌊16 * L0⌋ - 1) (⌊16 * L0⌋ + 2)) :
    ‖q‖ < binAnchor p := by
  have hp_le := (Finset.mem_Icc.mp hp).1
  have hfl : 16 * L0 < (⌊16 * L0⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have habs := abs_lt.mp hwin
  have hp_cast : ((⌊16 * L0⌋ - 1 : ℤ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_le
  push_cast at hp_cast
  have hdiv : Lx - 5 / 32 < (p : ℝ) / 16 := by linarith
  have hexp_gt : Real.exp (Lx - 5 / 32) < binAnchor p := Real.exp_lt_exp.mpr hdiv
  have h27 : (1 / 2 : ℝ) < Real.exp (-5 / 32) := by
    have h1 := Real.add_one_le_exp (-5 / 32 : ℝ)
    linarith
  calc ‖q‖
    _ < (1 / 2) * Real.exp Lx := hq
    _ < Real.exp (-5 / 32) * Real.exp Lx :=
        mul_lt_mul_of_pos_right h27 (Real.exp_pos Lx)
    _ = Real.exp (Lx - 5 / 32) := by rw [← Real.exp_add]; ring_nf
    _ < binAnchor p := hexp_gt

theorem contDiffOn_largePrefactorOrd_shift (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r0 : Fin G.primaryCount) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
    (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)) (j : ℕ)
    {Ω : Set (ComplexSpace (n + k))}
    (hΩ : Ω ⊆ {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G}) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => flagShiftFrom (additiveChartExtension G) j
          (largePrefactorShift hmodel X G r0 n' π γ δ) x *
        largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x)) Ω := by
  let E := additiveChartExtension G
  have han : AnalyticOnNhd ℂ
      (fun x => flagShiftFrom E j (largePrefactorShift hmodel X G r0 n' π γ δ) x *
        largePrefactorOrd hmodel X G r0 n' π γ δ (complexOrdinaryPart x))
      {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G} := by
    intro x hx
    have htarget := additiveGeomOrdDomain_subset_target X G hx
    have hE : complexOrdinaryPart x ∈ E.domain := htarget.1.1.1.1.1
    have hc0 : complexOrdinaryPart x ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
    have hc1 : complexOrdinaryPart x ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
    have hord := analyticAt_complexOrdinaryPart_local x
    have hbg (u : Fin m) : AnalyticAt ℂ (fun z => E.background (complexOrdinaryPart z) u) x :=
      analyticAt_comp_of hord (E.background_analytic u _ hE)
    have hshift := analyticAt_flagShiftFrom_local E j
      (largePrefactorShift hmodel X G r0 n' π γ δ) hE
    have h1 : AnalyticAt ℂ
        (fun z => Complex.exp (-(n' : ℂ) *
          (chartClock1Ord G (complexOrdinaryPart z) -
            chartClock0Ord G (complexOrdinaryPart z)))) x :=
      (analyticAt_const.mul ((analyticAt_comp_of hord (analyticAt_chartClock1Ord G hc1)).sub
        (analyticAt_comp_of hord (analyticAt_chartClock0Ord G hc0)))).cexp
    have h2 : AnalyticAt ℂ
        (fun z => Complex.exp (((π.1 : ℂ) / (X.denominator : ℂ)) *
          ((Real.log ((G.primary r0).coefficient (primaryLead (G.primary r0))) : ℂ) +
            E.background (complexOrdinaryPart z) (primaryLead (G.primary r0))))) x :=
      (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
    have h3 : AnalyticAt ℂ
        (fun z => Complex.exp (((π.2.1 : ℂ) / (X.denominator : ℂ)) *
          ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
            E.background (complexOrdinaryPart z) (additiveOuterLeadNode hmodel G)))) x :=
      (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
    have hchoice (uLead : Fin m) (o : Option (Fin m)) :
        AnalyticAt ℂ (fun z => logChoiceOrd E uLead (complexOrdinaryPart z) o) x := by
      cases o with
      | none => exact analyticAt_const
      | some v =>
          by_cases hv : F.coefficient uLead v ≠ 0
          · have heq :
                (fun z : ComplexSpace (n + k) =>
                  logChoiceOrd E uLead (complexOrdinaryPart z) (some v)) =
                fun z : ComplexSpace (n + k) => (F.coefficient uLead v : ℂ) *
                  Complex.exp (E.background (complexOrdinaryPart z) v) := by
              ext z; unfold logChoiceOrd; exact ite_eq_left hv
            rw [heq]
            exact analyticAt_const.mul ((hbg v).cexp)
          · have heq :
                (fun z : ComplexSpace (n + k) =>
                  logChoiceOrd E uLead (complexOrdinaryPart z) (some v)) =
                fun _ : ComplexSpace (n + k) => 0 := by
              ext z; unfold logChoiceOrd; exact ite_eq_right hv
            rw [heq]
            exact analyticAt_const
    have hp1 : AnalyticAt ℂ
        (fun z => ∏ t : Fin π.2.2.1,
          logChoiceOrd E (primaryLead (G.primary r0)) (complexOrdinaryPart z) (γ t)) x :=
      Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (γ t)
    have hp2 : AnalyticAt ℂ
        (fun z => ∏ t : Fin π.2.2.2,
          logChoiceOrd E (additiveOuterLeadNode hmodel G) (complexOrdinaryPart z) (δ t)) x :=
      Finset.analyticAt_fun_prod _ fun t _ => hchoice _ (δ t)
    exact hshift.mul ((((h1.mul h2).mul h3).mul hp1).mul hp2)
  exact (((han.mono hΩ).restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top

theorem contDiffOn_boundedPrefactorOrd_shift (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (n' : ℕ) (bpow : ℤ) {fpow : ℕ} (δ : Fin fpow → Option (Fin m)) (j : ℕ)
    {Ω : Set (ComplexSpace (n + k))}
    (hΩ : Ω ⊆ {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G}) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => flagShiftFrom (additiveChartExtension G) j
          (boundedPrefactorShift hmodel X G n' bpow δ) x *
        boundedPrefactorOrd hmodel X G n' bpow δ (complexOrdinaryPart x)) Ω := by
  let E := additiveChartExtension G
  have han : AnalyticOnNhd ℂ
      (fun x => flagShiftFrom E j (boundedPrefactorShift hmodel X G n' bpow δ) x *
        boundedPrefactorOrd hmodel X G n' bpow δ (complexOrdinaryPart x))
      {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G} := by
    intro x hx
    have htarget := additiveGeomOrdDomain_subset_target X G hx
    have hE : complexOrdinaryPart x ∈ E.domain := htarget.1.1.1.1.1
    have hc0 : complexOrdinaryPart x ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
    have hc1 : complexOrdinaryPart x ∈ (additiveChartData G).clock1.domain := htarget.1.1.1.2
    have hord := analyticAt_complexOrdinaryPart_local x
    have hbg (u : Fin m) : AnalyticAt ℂ (fun z => E.background (complexOrdinaryPart z) u) x :=
      analyticAt_comp_of hord (E.background_analytic u _ hE)
    have hshift := analyticAt_flagShiftFrom_local E j
      (boundedPrefactorShift hmodel X G n' bpow δ) hE
    have h1 : AnalyticAt ℂ
        (fun z => Complex.exp (-(n' : ℂ) *
          (chartClock1Ord G (complexOrdinaryPart z) -
            chartClock0Ord G (complexOrdinaryPart z)))) x :=
      (analyticAt_const.mul ((analyticAt_comp_of hord (analyticAt_chartClock1Ord G hc1)).sub
        (analyticAt_comp_of hord (analyticAt_chartClock0Ord G hc0)))).cexp
    have h2 : AnalyticAt ℂ
        (fun z => Complex.exp (((bpow : ℂ) / (X.denominator : ℂ)) *
          ((Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
            E.background (complexOrdinaryPart z) (additiveOuterLeadNode hmodel G)))) x :=
      (analyticAt_const.mul (analyticAt_const.add (hbg _))).cexp
    have hchoice (o : Option (Fin m)) :
        AnalyticAt ℂ
          (fun z => logChoiceOrd E (additiveOuterLeadNode hmodel G) (complexOrdinaryPart z) o) x := by
      cases o with
      | none => exact analyticAt_const
      | some v =>
          by_cases hv : F.coefficient (additiveOuterLeadNode hmodel G) v ≠ 0
          · have heq :
                (fun z : ComplexSpace (n + k) => logChoiceOrd E (additiveOuterLeadNode hmodel G)
                  (complexOrdinaryPart z) (some v)) =
                fun z : ComplexSpace (n + k) =>
                  (F.coefficient (additiveOuterLeadNode hmodel G) v : ℂ) *
                    Complex.exp (E.background (complexOrdinaryPart z) v) := by
              ext z; unfold logChoiceOrd; exact ite_eq_left hv
            rw [heq]
            exact analyticAt_const.mul ((hbg v).cexp)
          · have heq :
                (fun z : ComplexSpace (n + k) => logChoiceOrd E (additiveOuterLeadNode hmodel G)
                  (complexOrdinaryPart z) (some v)) =
                fun _ : ComplexSpace (n + k) => 0 := by
              ext z; unfold logChoiceOrd; exact ite_eq_right hv
            rw [heq]
            exact analyticAt_const
    have hp : AnalyticAt ℂ
        (fun z => ∏ t : Fin fpow,
          logChoiceOrd E (additiveOuterLeadNode hmodel G) (complexOrdinaryPart z) (δ t)) x :=
      Finset.analyticAt_fun_prod _ fun t _ => hchoice (δ t)
    exact hshift.mul ((h1.mul h2).mul hp)
  exact (((han.mono hΩ).restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top

theorem ordinary_clock0_mem_innerRoom_on_geomOrd (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) {v : BoundedOrdinaryInput D.ordinaryDomain}
    (hv : G.clockExpression 0 = .ordinary v) (sign : Bool)
    {w : ComplexSpace n} (hw : w ∈ additiveGeomOrdDomain X G) :
    chartClock0Ord G w ∈ additiveInnerRoom X.threshold X.angle sign ∧
      chartClock0Ord G w ∈ Complex.slitPlane := by
  have htarget := additiveGeomOrdDomain_subset_target X G hw
  have hord := htarget.2.2.2.2
  rw [hv] at hord
  obtain ⟨hth_b, _, _⟩ := ordinary_innerClock_mem_innerRoom X G hv D.ordinary_contains
  have hre : X.threshold < (chartClock0Ord G w).re := by linarith [hord.1]
  have hre_pos : 0 < (chartClock0Ord G w).re :=
    lt_trans (lt_trans zero_lt_one X.threshold_large) hre
  have him_abs : |(chartClock0Ord G w).im| <
      (X.angle / 2) * (chartClock0Ord G w).re :=
    lt_of_lt_of_le hord.2.1
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hre_pos.le)
  have hang : -(X.angle * (chartClock0Ord G w).re) <
      (if sign then (chartClock0Ord G w).im else -(chartClock0Ord G w).im) := by
    have habs := abs_lt.mp him_abs
    have ha := X.angle_positive
    cases sign
    · change -(X.angle * (chartClock0Ord G w).re) < -(chartClock0Ord G w).im
      nlinarith
    · change -(X.angle * (chartClock0Ord G w).re) < (chartClock0Ord G w).im
      nlinarith
  exact ⟨⟨hre, hang⟩, Or.inl hre_pos⟩

theorem additivePrefixDomain_subset_extractDomain (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (sign : Bool) (j : ℕ) :
    additivePrefixDomain hmodel X G sign j ⊆
      (additiveGeomPresentation hmodel X G).extractDomain j := by
  intro x hx
  unfold additivePrefixDomain at hx
  dsimp only at hx
  cases hc : G.clockExpression 0 with
  | ordinary _ =>
      rw [hc] at hx
      dsimp only at hx
      by_cases h : j ≤ flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G))
      · rw [ite_eq_left h] at hx; exact hx.1
      · rw [ite_eq_right h] at hx; exact hx
  | primary r0 =>
      rw [hc] at hx
      dsimp only at hx
      by_cases h1 : j ≤ min (primaryLead (G.primary r0)).val
          (flagFirstIndex (F.coefficient (additiveOuterLeadNode hmodel G) -
            F.coefficient (primaryLead (G.primary r0))))
      · rw [ite_eq_left h1] at hx; exact hx.1
      · rw [ite_eq_right h1] at hx
        by_cases h2 : j ≤ (primaryLead (G.primary r0)).val
        · rw [ite_eq_left h2] at hx; exact hx.1
        · rw [ite_eq_right h2] at hx; exact hx

theorem contDiffOn_additivePrefixValue (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j) :
    ContDiffOn ℝ (⊤ : ℕ∞) (additivePrefixValue hmodel X G word sign j hj α)
      (additivePrefixDomain hmodel X G sign j) := by
  classical
  let E := additiveChartExtension G
  let P := additiveGeomPresentation hmodel X G
  let i := additiveOuterLeadNode hmodel G
  let s := flagFirstIndex (F.coefficient i)
  let n' := additiveCharge hmodel G α
  let Ω := additivePrefixDomain hmodel X G sign j
  have hΩ_open : IsOpen Ω := isOpen_additivePrefixDomain hmodel X G sign j
  have hΩ_extract : Ω ⊆ P.extractDomain j :=
    additivePrefixDomain_subset_extractDomain hmodel X G sign j
  have hΩ_ord : Ω ⊆ {x | complexOrdinaryPart x ∈ additiveGeomOrdDomain X G} :=
    fun x hx => (hΩ_extract hx).1
  have hΩ_E : Ω ⊆ {x | complexOrdinaryPart x ∈ E.domain} :=
    fun x hx => P.ordinaryDomain_chart (hΩ_ord hx)
  have houtLog_an : AnalyticOnNhd ℂ (outerLeadLog hmodel G) Ω := fun x hx =>
    analyticAt_const.add (analyticAt_nodeScaleLog E i (hΩ_E hx))
  unfold additivePrefixValue
  dsimp only
  cases hc : G.clockExpression 0 with
  | ordinary v =>
      dsimp only
      by_cases hjs : j ≤ s
      · rw [ite_eq_left hjs]
        apply contDiffOn_binWindow_single hΩ_open houtLog_an
        intro x₀ hx₀
        let U₀ : Set (ComplexSpace (n + k)) :=
          Ω ∩ (fun x => |(16 * (outerLeadLog hmodel G x).re) -
            (16 * (outerLeadLog hmodel G x₀).re)|) ⁻¹' Iio (1 / 2)
        have hU₀_open : IsOpen U₀ := by
          have hOn : ContinuousOn
              (fun x => |(16 * (outerLeadLog hmodel G x).re) -
                (16 * (outerLeadLog hmodel G x₀).re)|) Ω := fun z hz =>
            (continuous_abs.continuousAt.comp
              ((continuous_const.continuousAt.mul
                (Complex.continuous_re.continuousAt.comp (houtLog_an z hz).continuousAt)).sub
                continuousAt_const)).continuousWithinAt
          exact hOn.isOpen_inter_preimage hΩ_open isOpen_Iio
        refine ⟨U₀, hU₀_open, ⟨hx₀, by simp [Set.mem_preimage, Set.mem_Iio]⟩,
          fun _ hz => hz.1, fun p hp => ?_⟩
        refine ContDiffOn.sum fun π _ => ContDiffOn.sum fun δ _ => ?_
        refine (contDiffOn_boundedPrefactorOrd_shift hmodel X G n' π.2.1 δ j
          (fun z hz => hΩ_ord hz.1)).mul ?_
        let Uparam : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n)) :=
          {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
            ‖chartClock0Ord G y.2.2‖ < binAnchor p ∧
            ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p <
              64 * ‖chartClock0Ord G y.2.2‖}
        let V : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
          fun y =>
            boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ) (y.1, y.2.2) *
              ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                X.fringe word sign n' π jQ (binAnchor p) (chartClock0Ord G y.2.2)
                  (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                  invClockQ hmodel X G (y.1, y.2.2) ^ jQ
        have hV_an : AnalyticOnNhd ℂ V Uparam := by
          intro y hy
          have htarget := additiveGeomOrdDomain_subset_target X G hy.1.1
          have hE_y : y.2.2 ∈ E.domain := htarget.1.1.1.1.1
          have hc0_y : y.2.2 ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
          have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
          obtain ⟨hq_in, hq_slit⟩ :=
            ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hy.1.1
          have hqv : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => chartClock0Ord G z.2.2) y :=
            analyticAt_comp_of (analyticAt_proj22_local y) (analyticAt_chartClock0Ord G hc0_y)
          have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
            (analyticAt_additiveThetaQ hmodel X G hy.1.1)
          have hlogQ : AnalyticAt ℂ
              (fun z => Complex.log (1 + additiveThetaQ hmodel G (z.1, z.2.2))) y :=
            (analyticAt_const.add haθQ).clog
              (slitPlane_one_add_of_norm_lt_half (lt_trans hy.1.2.1 (by norm_num)))
          have hbg_i : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => E.background z.2.2 i) y :=
            analyticAt_comp_of (analyticAt_proj22_local y) (E.background_analytic i _ hE_y)
          have hpref : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) =>
                boundedFringePrefactorUnit hmodel X G π (logChoiceUnitCount δ) (z.1, z.2.2)) y :=
            ((((hqv.cpow analyticAt_const hq_slit).mul ((hqv.clog hq_slit).pow π.2.2.1)).mul
              ((analyticAt_const.mul hlogQ).cexp)).mul
              (((analyticAt_const.add hbg_i).add hlogQ).pow _))
          have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
            (analyticAt_additiveSmallArgs hmodel X G hy.1.1
              (lt_trans hy.1.2.1 (by norm_num)) (lt_trans hy.1.2.2.1 (by norm_num)))
          have hbnd : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
            analyticAt_comp_of (analyticAt_proj22_local y)
              (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
          refine hpref.mul (Finset.analyticAt_fun_sum _ fun jQ _ => ?_)
          have hf_at := X.fringe_analytic word sign n' π jQ (binAnchor p)
            (chartClock0Ord G y.2.2, additiveSmallArgs hmodel X G (y.1, y.2.2),
              chartBoundedOrd G y.2.2)
            ⟨hq_in, hy.2.1, hy.1.2.2.2, hroom_y, hy.2.2⟩
          exact (analyticAt_comp_of (hqv.prod (hargs.prod hbnd)) hf_at).mul
            ((analyticAt_invClockQ hmodel X G hy.1).pow jQ)
        have hex_an : AnalyticOnNhd ℂ
            (paramExtract P V (fun _ => 0) j hj
              (α - restrictSpacePrefix j hj (boundedPrefactorShift hmodel X G n' π.2.1 δ))) U₀ := by
          intro x hx
          have hx_dom := hx.1
          unfold Ω additivePrefixDomain at hx_dom
          rw [hc] at hx_dom
          dsimp only at hx_dom
          rw [ite_eq_left hjs] at hx_dom
          have hq_eq : chartClock0Val G x = chartClock0Ord G (complexOrdinaryPart x) :=
            chartClock0Val_ordinary G hc x
          have hq_lt : ‖chartClock0Ord G (complexOrdinaryPart x)‖ < binAnchor p := by
            rw [← hq_eq]
            exact norm_lt_binAnchor_of_window hx_dom.2.1 hx.2 hp
          have hrat : ‖additiveSmallArgs hmodel X G ((P.pointAt j x).1, complexOrdinaryPart x) 0‖ ^
              X.denominator * binAnchor p < 64 * ‖chartClock0Ord G (complexOrdinaryPart x)‖ := by
            rw [← hq_eq]
            exact mul_exp_lt_of_binWindow (by positivity) hx_dom.2.2 hx.2 hp
          exact analyticAt_paramExtract P hV_an j hj _ hx_dom.1.1 analyticAt_const
            ⟨geomRoom_subset_wideRoom hmodel X G hx_dom.1.2, hq_lt, hrat⟩
        exact ((hex_an.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top
      · rw [ite_eq_right hjs]
        refine ContDiffOn.sum fun π _ => ContDiffOn.sum fun δ _ => ?_
        refine (contDiffOn_boundedPrefactorOrd_shift hmodel X G n' π.1 δ j hΩ_ord).mul ?_
        let Uparam : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n)) :=
          {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}
        let α' := α - restrictSpacePrefix j hj (boundedPrefactorShift hmodel X G n' π.1 δ)
        let B := matchesBoundAux P j hj α' j + 1
        let V : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
          fun y =>
            boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) (y.1, y.2.2) *
              ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
                X.boundedFormal word sign n' π ![κ0, κ1] (chartClock0Ord G y.2.2)
                  (chartBoundedOrd G y.2.2) *
                  (y.1 (slotHQ m) * unitPower (-1 / (X.denominator : ℝ))
                    (additiveThetaQ hmodel G (y.1, y.2.2))) ^ κ0 *
                  (additiveSmallArgs hmodel X G (y.1, y.2.2) 2) ^ κ1
        have hV_an : AnalyticOnNhd ℂ V Uparam := by
          intro y hy
          have htarget := additiveGeomOrdDomain_subset_target X G hy.1
          have hE_y : y.2.2 ∈ E.domain := htarget.1.1.1.1.1
          have hc0_y : y.2.2 ∈ (additiveChartData G).clock0.domain := htarget.1.1.1.1.2
          have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
          obtain ⟨hq_in, _⟩ :=
            ordinary_clock0_mem_innerRoom_on_geomOrd X G hc sign hy.1
          have hqv : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => chartClock0Ord G z.2.2) y :=
            analyticAt_comp_of (analyticAt_proj22_local y) (analyticAt_chartClock0Ord G hc0_y)
          have haθQ := analyticAt_comp_of (analyticAt_proj1_22_local y)
            (analyticAt_additiveThetaQ hmodel X G hy.1)
          have hlogQ : AnalyticAt ℂ
              (fun z => Complex.log (1 + additiveThetaQ hmodel G (z.1, z.2.2))) y :=
            (analyticAt_const.add haθQ).clog
              (slitPlane_one_add_of_norm_lt_half (lt_trans hy.2.1 (by norm_num)))
          have hbg_i : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => E.background z.2.2 i) y :=
            analyticAt_comp_of (analyticAt_proj22_local y) (E.background_analytic i _ hE_y)
          have hpref : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) =>
                boundedPrefactorUnit hmodel X G π.1 (logChoiceUnitCount δ) (z.1, z.2.2)) y :=
            ((analyticAt_const.mul hlogQ).cexp).mul
              (((analyticAt_const.add hbg_i).add hlogQ).pow _)
          have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
            (analyticAt_additiveSmallArgs hmodel X G hy.1
              (lt_trans hy.2.1 (by norm_num)) (lt_trans hy.2.2.1 (by norm_num)))
          have hbnd : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
            analyticAt_comp_of (analyticAt_proj22_local y)
              (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
          have hslot0 : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => z.1 (slotHQ m)) y :=
            analyticAt_comp_of (analyticAt_fst (p := y))
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (5 + 6 * m) => ℂ)
                (slotHQ m)).analyticAt y.1)
          refine hpref.mul (Finset.analyticAt_fun_sum _ fun κ0 _ =>
            Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
          have hbf := X.boundedFormal_analytic word sign n' π ![κ0, κ1]
            (chartClock0Ord G y.2.2, chartBoundedOrd G y.2.2) ⟨hq_in, hroom_y⟩
          exact (((analyticAt_comp_of (hqv.prod hbnd) hbf).mul
            ((hslot0.mul ((analyticAt_const.mul hlogQ).cexp)).pow κ0)).mul
            (((analyticAt_pi_iff.mp hargs) 2).pow κ1))
        have hex_an : AnalyticOnNhd ℂ (paramExtract P V (fun _ => 0) j hj α') Ω := fun x hx =>
          analyticAt_paramExtract P hV_an j hj α' (hΩ_extract hx).1 analyticAt_const
            (geomRoom_subset_wideRoom hmodel X G (hΩ_extract hx).2)
        exact ((hex_an.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top
  | primary r0 =>
      dsimp only
      let l := primaryLead (G.primary r0)
      let sl := flagFirstIndex (F.coefficient l)
      let r := flagFirstIndex (F.coefficient i - F.coefficient l)
      have hinLog_an : AnalyticOnNhd ℂ (innerLeadLog G r0) Ω := fun x hx =>
        analyticAt_const.add (analyticAt_nodeScaleLog E l (hΩ_E hx))
      have hc0_an : AnalyticOnNhd ℂ (chartClock0Val G) Ω := fun x hx =>
        analyticAt_chartClock0Val G (additiveGeomOrdDomain_subset_target X G (hΩ_ord hx)).1.1
      by_cases hp0 : j ≤ min l.val r
      · rw [ite_eq_left hp0]
        apply contDiffOn_binWindow_single hΩ_open houtLog_an
        intro x₀ hx₀
        let U₀ : Set (ComplexSpace (n + k)) :=
          Ω ∩ (fun x => |(16 * (outerLeadLog hmodel G x).re) -
            (16 * (outerLeadLog hmodel G x₀).re)|) ⁻¹' Iio (1 / 2)
        have hU₀_open : IsOpen U₀ := by
          have hOn : ContinuousOn
              (fun x => |(16 * (outerLeadLog hmodel G x).re) -
                (16 * (outerLeadLog hmodel G x₀).re)|) Ω := fun z hz =>
            (continuous_abs.continuousAt.comp
              ((continuous_const.continuousAt.mul
                (Complex.continuous_re.continuousAt.comp (houtLog_an z hz).continuousAt)).sub
                continuousAt_const)).continuousWithinAt
          exact hOn.isOpen_inter_preimage hΩ_open isOpen_Iio
        refine ⟨U₀, hU₀_open, ⟨hx₀, by simp [Set.mem_preimage, Set.mem_Iio]⟩,
          fun _ hz => hz.1, fun p hp => ?_⟩
        refine ContDiffOn.sum fun π _ => ContDiffOn.sum fun γ _ => ContDiffOn.sum fun δ _ => ?_
        refine (contDiffOn_largePrefactorOrd_shift hmodel X G r0 n' π γ δ j
          (fun z hz => hΩ_ord hz.1)).mul ?_
        let Uparam : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n)) :=
          {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
            y.2.1 ∈ additiveInnerRoom X.threshold X.angle sign ∧
            ‖y.2.1‖ < binAnchor p ∧
            ‖additiveSmallArgs hmodel X G (y.1, y.2.2) 0‖ ^ X.denominator * binAnchor p <
              64 * ‖y.2.1‖}
        let V : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
          fun y =>
            largePrefactorUnit hmodel X G r0 π
              (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
              ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                X.fringe word sign n' π jQ (binAnchor p) y.2.1
                  (additiveSmallArgs hmodel X G (y.1, y.2.2)) (chartBoundedOrd G y.2.2) *
                  invClockQ hmodel X G (y.1, y.2.2) ^ jQ
        have hV_an : AnalyticOnNhd ℂ V Uparam := by
          intro y hy
          have htarget := additiveGeomOrdDomain_subset_target X G hy.1.1
          have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
          have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
            (analyticAt_additiveSmallArgs hmodel X G hy.1.1
              (lt_trans hy.1.2.1 (by norm_num)) (lt_trans hy.1.2.2.1 (by norm_num)))
          have hbnd : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
            analyticAt_comp_of (analyticAt_proj22_local y)
              (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
          have hq_snd : AnalyticAt ℂ
              (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
            analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_fst (p := y.2))
          refine (analyticAt_largePrefactorUnit hmodel X G r0 π _ _ hy.1).mul
            (Finset.analyticAt_fun_sum _ fun jQ _ => ?_)
          have hf_at := X.fringe_analytic word sign n' π jQ (binAnchor p)
            (y.2.1, additiveSmallArgs hmodel X G (y.1, y.2.2), chartBoundedOrd G y.2.2)
            ⟨hy.2.1, hy.2.2.1, hy.1.2.2.2, hroom_y, hy.2.2.2⟩
          exact (analyticAt_comp_of (hq_snd.prod (hargs.prod hbnd)) hf_at).mul
            ((analyticAt_invClockQ hmodel X G hy.1).pow jQ)
        have hex_an : AnalyticOnNhd ℂ
            (paramExtract P V (chartClock0Val G) j hj
              (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))) U₀ := by
          intro x hx
          have hx_dom := hx.1
          unfold Ω additivePrefixDomain at hx_dom
          rw [hc] at hx_dom
          dsimp only at hx_dom
          rw [ite_eq_left hp0] at hx_dom
          exact analyticAt_paramExtract P hV_an j hj _ hx_dom.1.1 (hc0_an x hx.1)
            ⟨geomRoom_subset_wideRoom hmodel X G hx_dom.1.2, hx_dom.2.1,
              norm_lt_binAnchor_of_window hx_dom.2.2.2.1 hx.2 hp,
              mul_exp_lt_of_binWindow (by positivity) hx_dom.2.2.2.2 hx.2 hp⟩
        exact ((hex_an.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top
      · rw [ite_eq_right hp0]
        by_cases hls : l.val < j ∧ j ≤ s
        · rw [ite_eq_left hls]
          apply contDiffOn_binWindow_single hΩ_open houtLog_an
          intro x₀ hx₀
          refine ⟨Ω, hΩ_open, hx₀, subset_rfl, fun p _ => ?_⟩
          apply contDiffOn_binWindow_single hΩ_open hinLog_an
          intro x₁ hx₁
          refine ⟨Ω, hΩ_open, hx₁, subset_rfl, fun p' _ => ?_⟩
          refine ContDiffOn.sum fun π _ => ContDiffOn.sum fun γ _ => ContDiffOn.sum fun δ _ => ?_
          refine (contDiffOn_largePrefactorOrd_shift hmodel X G r0 n' π γ δ j hΩ_ord).mul ?_
          let Uparam : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n)) :=
            {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}
          let α' := α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)
          let V : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
            fun y =>
              largePrefactorUnit hmodel X G r0 π
                (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                ∑ jQ ∈ Finset.range (binOrderOuter X G word sign n' p),
                  ∑ jq ∈ Finset.range (binOrderInner X word sign n' p'),
                    chargeSeries
                      (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
                      (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
                      invClockQ hmodel X G (y.1, y.2.2) ^ jQ *
                      invClockInner X G (y.1, y.2.2) ^ jq
          have hV_an : AnalyticOnNhd ℂ V Uparam := by
            intro y hy
            refine (analyticAt_largePrefactorUnit hmodel X G r0 π _ _ hy).mul
              (Finset.analyticAt_fun_sum _ fun jQ _ => Finset.analyticAt_fun_sum _ fun jq _ => ?_)
            exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq y hy).mul
              ((analyticAt_invClockQ hmodel X G hy).pow jQ)).mul
              ((analyticAt_invClockInner hmodel X G hy).pow jq))
          have hex_an : AnalyticOnNhd ℂ (paramExtract P V (fun _ => 0) j hj α') Ω := fun x hx =>
            analyticAt_paramExtract P hV_an j hj α' (hΩ_extract hx).1 analyticAt_const
              (geomRoom_subset_wideRoom hmodel X G (hΩ_extract hx).2)
          exact ((hex_an.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top
        · rw [ite_eq_right hls]
          by_cases hjl : j ≤ l.val
          · rw [ite_eq_left hjl]
            refine ContDiffOn.sum fun π _ => ContDiffOn.sum fun γ _ => ContDiffOn.sum fun δ _ => ?_
            refine (contDiffOn_largePrefactorOrd_shift hmodel X G r0 n' π γ δ j hΩ_ord).mul ?_
            let Uparam : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n)) :=
              {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G ∧
                y.2.1 ∈ additiveInnerRoom X.threshold X.angle sign}
            let B := matchesBoundAux P j hj
              (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)) j + 1
            let V : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
              fun y =>
                largePrefactorUnit hmodel X G r0 π
                  (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                  ∑ jQ ∈ Finset.range B, ∑ κ0 ∈ Finset.range B, ∑ κ1 ∈ Finset.range B,
                    X.infinite word sign n' π jQ ![κ0, κ1] y.2.1
                      (chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)))
                      (chartBoundedOrd G y.2.2) *
                      (additiveSmallArgs hmodel X G (y.1, y.2.2) 0) ^ κ0 *
                      (additiveSmallArgs hmodel X G (y.1, y.2.2) 1) ^ κ1 *
                      invClockQ hmodel X G (y.1, y.2.2) ^ jQ
            have hV_an : AnalyticOnNhd ℂ V Uparam := by
              intro y hy
              have htarget := additiveGeomOrdDomain_subset_target X G hy.1.1
              have hroom_y : chartBoundedOrd G y.2.2 ∈ X.room := htarget.1.2
              have hargs := analyticAt_comp_of (analyticAt_proj1_22_local y)
                (analyticAt_additiveSmallArgs hmodel X G hy.1.1
                  (lt_trans hy.1.2.1 (by norm_num)) (lt_trans hy.1.2.2.1 (by norm_num)))
              have htail : AnalyticAt ℂ
                  (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) =>
                    chargeTail (additiveSmallArgs hmodel X G (z.1, z.2.2))) y := by
                apply analyticAt_pi_iff.mpr
                intro idx
                fin_cases idx
                · exact (analyticAt_pi_iff.mp hargs) 2
                · exact (analyticAt_pi_iff.mp hargs) 3
                · exact (analyticAt_pi_iff.mp hargs) 4
              have htail_ball :
                  chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)) ∈
                    Metric.ball 0 X.radius := by
                have hb5 := hy.1.2.2.2
                rw [Metric.mem_ball, dist_zero_right] at hb5 ⊢
                refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_
                  |>.trans_lt hb5
                intro idx
                fin_cases idx
                · exact norm_le_pi_norm _ 2
                · exact norm_le_pi_norm _ 3
                · exact norm_le_pi_norm _ 4
              have hbnd : AnalyticAt ℂ
                  (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => chartBoundedOrd G z.2.2) y :=
                analyticAt_comp_of (analyticAt_proj22_local y)
                  (analyticAt_chartBoundedOrd G fun idx => Set.mem_iInter.mp htarget.1.1.2 idx)
              have hq_snd : AnalyticAt ℂ
                  (fun z : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) => z.2.1) y :=
                analyticAt_comp_of (analyticAt_snd (p := y)) (analyticAt_fst (p := y.2))
              refine (analyticAt_largePrefactorUnit hmodel X G r0 π _ _ hy.1).mul
                (Finset.analyticAt_fun_sum _ fun jQ _ =>
                  Finset.analyticAt_fun_sum _ fun κ0 _ =>
                    Finset.analyticAt_fun_sum _ fun κ1 _ => ?_)
              have hinf := X.infinite_analytic word sign n' π jQ ![κ0, κ1]
                (y.2.1, chargeTail (additiveSmallArgs hmodel X G (y.1, y.2.2)),
                  chartBoundedOrd G y.2.2)
                ⟨hy.2, htail_ball, hroom_y⟩
              exact ((((analyticAt_comp_of (hq_snd.prod (htail.prod hbnd)) hinf).mul
                (((analyticAt_pi_iff.mp hargs) 0).pow κ0)).mul
                (((analyticAt_pi_iff.mp hargs) 1).pow κ1)).mul
                ((analyticAt_invClockQ hmodel X G hy.1).pow jQ))
            have hex_an : AnalyticOnNhd ℂ
                (paramExtract P V (chartClock0Val G) j hj
                  (α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ))) Ω := by
              intro x hx
              have hx_dom := hx
              unfold Ω additivePrefixDomain at hx_dom
              rw [hc] at hx_dom
              dsimp only at hx_dom
              rw [ite_eq_right hp0, ite_eq_left hjl] at hx_dom
              exact analyticAt_paramExtract P hV_an j hj _ hx_dom.1.1 (hc0_an x hx)
                ⟨geomRoom_subset_wideRoom hmodel X G hx_dom.1.2, hx_dom.2.1⟩
            exact ((hex_an.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top
          · rw [ite_eq_right hjl]
            by_cases hjsl : j ≤ sl
            · rw [ite_eq_left hjsl]
              apply contDiffOn_binWindow_single hΩ_open hinLog_an
              intro x₀ hx₀
              refine ⟨Ω, hΩ_open, hx₀, subset_rfl, fun p' _ => ?_⟩
              refine ContDiffOn.sum fun π _ => ContDiffOn.sum fun γ _ => ContDiffOn.sum fun δ _ => ?_
              refine (contDiffOn_largePrefactorOrd_shift hmodel X G r0 n' π γ δ j hΩ_ord).mul ?_
              let Uparam : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n)) :=
                {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}
              let α' := α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)
              let B := matchesBoundAux P j hj α' j + 1
              let V : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
                fun y =>
                  largePrefactorUnit hmodel X G r0 π
                    (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                    ∑ jQ ∈ Finset.range B,
                      ∑ jq ∈ Finset.range (binOrderInner X word sign n' p'),
                        chargeSeries
                          (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
                          (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
                          invClockQ hmodel X G (y.1, y.2.2) ^ jQ *
                          invClockInner X G (y.1, y.2.2) ^ jq
              have hV_an : AnalyticOnNhd ℂ V Uparam := by
                intro y hy
                refine (analyticAt_largePrefactorUnit hmodel X G r0 π _ _ hy).mul
                  (Finset.analyticAt_fun_sum _ fun jQ _ =>
                    Finset.analyticAt_fun_sum _ fun jq _ => ?_)
                exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq y hy).mul
                  ((analyticAt_invClockQ hmodel X G hy).pow jQ)).mul
                  ((analyticAt_invClockInner hmodel X G hy).pow jq))
              have hex_an : AnalyticOnNhd ℂ (paramExtract P V (fun _ => 0) j hj α') Ω := fun x hx =>
                analyticAt_paramExtract P hV_an j hj α' (hΩ_extract hx).1 analyticAt_const
                  (geomRoom_subset_wideRoom hmodel X G (hΩ_extract hx).2)
              exact ((hex_an.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top
            · rw [ite_eq_right hjsl]
              refine ContDiffOn.sum fun π _ => ContDiffOn.sum fun γ _ => ContDiffOn.sum fun δ _ => ?_
              refine (contDiffOn_largePrefactorOrd_shift hmodel X G r0 n' π γ δ j hΩ_ord).mul ?_
              let Uparam : Set ((Fin P.count → ℂ) × (ℂ × ComplexSpace n)) :=
                {y | (y.1, y.2.2) ∈ additiveGeomWideRoom hmodel X G}
              let α' := α - restrictSpacePrefix j hj (largePrefactorShift hmodel X G r0 n' π γ δ)
              let B := matchesBoundAux P j hj α' j + 1
              let V : (Fin P.count → ℂ) × (ℂ × ComplexSpace n) → ℂ :=
                fun y =>
                  largePrefactorUnit hmodel X G r0 π
                    (logChoiceUnitCount γ) (logChoiceUnitCount δ) (y.1, y.2.2) *
                    ∑ jQ ∈ Finset.range B, ∑ jq ∈ Finset.range B,
                      chargeSeries
                        (fun κ => X.formal word sign n' π jQ jq κ (chartBoundedOrd G y.2.2))
                        (additiveSmallArgs hmodel X G (y.1, y.2.2)) *
                        invClockQ hmodel X G (y.1, y.2.2) ^ jQ *
                        invClockInner X G (y.1, y.2.2) ^ jq
              have hV_an : AnalyticOnNhd ℂ V Uparam := by
                intro y hy
                refine (analyticAt_largePrefactorUnit hmodel X G r0 π _ _ hy).mul
                  (Finset.analyticAt_fun_sum _ fun jQ _ =>
                    Finset.analyticAt_fun_sum _ fun jq _ => ?_)
                exact (((analyticOnNhd_formalSeries hmodel X G word sign n' π jQ jq y hy).mul
                  ((analyticAt_invClockQ hmodel X G hy).pow jQ)).mul
                  ((analyticAt_invClockInner hmodel X G hy).pow jq))
              have hex_an : AnalyticOnNhd ℂ (paramExtract P V (fun _ => 0) j hj α') Ω := fun x hx =>
                analyticAt_paramExtract P hV_an j hj α' (hΩ_extract hx).1 analyticAt_const
                  (geomRoom_subset_wideRoom hmodel X G (hΩ_extract hx).2)
              exact ((hex_an.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace).of_le le_top

theorem additiveCentral_independent_le_lead (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) {j : ℕ} (hj : j ≤ (additiveOuterLeadNode hmodel G).val) :
    (additiveCentral X (additiveChartData G) word).IndependentBefore
      (fun l => (F.freeNode l).val) j := by
  intro r x y _hx _hy hord hfree
  have hord' : complexOrdinaryPart x = complexOrdinaryPart y := funext hord
  have hfree' : ∀ q : Fin k, j ≤ (F.freeNode q).val →
      complexFreePart x q = complexFreePart y q := hfree
  change X.jet word (chartClock0Val G x) (chartClock1Val G x)
      (chartBoundedOrd G (complexOrdinaryPart x)) =
    X.jet word (chartClock0Val G y) (chartClock1Val G y)
      (chartBoundedOrd G (complexOrdinaryPart y))
  have hc0 : chartClock0Val G x = chartClock0Val G y := by
    apply clock0Val_eq_of_independent G j _ x y hord' hfree'
    cases hc : G.clockExpression 0 with
    | ordinary _ => trivial
    | primary r0 =>
        have hil := (inner_retirement_order_local hmodel G hc).1
        exact le_trans hj (le_of_lt hil)
  have hc1 : chartClock1Val G x = chartClock1Val G y := by
    rw [chartClock1Val_eq_sum, chartClock1Val_eq_sum, hord',
      additiveMap_clockExpression_one hmodel G]
    congr 1
    apply Finset.sum_congr rfl
    intro u _
    have hlead := (Classical.choose_spec
      (G.primary (additiveOuterPrimaryIndex hmodel G)).positive_leading).2
    change ∀ w, w < additiveOuterLeadNode hmodel G →
      (G.primary (additiveOuterPrimaryIndex hmodel G)).coefficient w = 0 at hlead
    by_cases hui : u < additiveOuterLeadNode hmodel G
    · simp [clockCoefficients_local, hlead u hui]
    · have hju : j ≤ u.val := le_trans hj (Nat.le_of_not_lt hui)
      rw [flagScales_eq_of_independent_local (additiveChartExtension G) x y j hord' hfree' u hju]
  rw [hc0, hc1, hord']

theorem additivePrefixValue_independent (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (x y : ComplexSpace (n + k))
    (hord : complexOrdinaryPart x = complexOrdinaryPart y)
    (hfree : ∀ q : Fin k, j ≤ (F.freeNode q).val → complexFreePart x q = complexFreePart y q) :
    additivePrefixValue hmodel X G word sign j hj α x =
      additivePrefixValue hmodel X G word sign j hj α y := by
  classical
  let E := additiveChartExtension G
  let P := additiveGeomPresentation hmodel X G
  let i := additiveOuterLeadNode hmodel G
  let s := flagFirstIndex (F.coefficient i)
  unfold additivePrefixValue
  dsimp only
  cases hc : G.clockExpression 0 with
  | ordinary _ =>
      dsimp only
      by_cases hjs : j ≤ s
      · rw [ite_eq_left hjs]
        have hout : outerLeadLog hmodel G x = outerLeadLog hmodel G y := by
          unfold outerLeadLog
          rw [nodeScaleLog_eq_of_independent E i j hjs x y hord hfree]
        rw [hout, hord]
        apply finsum_congr
        intro p
        apply congrArg ((binBump _ : ℂ) * ·)
        apply Finset.sum_congr rfl; intro π _
        apply Finset.sum_congr rfl; intro δ _
        refine congrArg₂ (· * ·) ?_
          (paramExtract_eq_of_independent_local P _ _ j hj _ x y hord hfree rfl)
        rw [flagShiftFrom_eq_of_independent_local E j _ x y hord hfree]
      · rw [ite_eq_right hjs]
        rw [hord]
        apply Finset.sum_congr rfl; intro π _
        apply Finset.sum_congr rfl; intro δ _
        refine congrArg₂ (· * ·) ?_
          (paramExtract_eq_of_independent_local P _ _ j hj _ x y hord hfree rfl)
        rw [flagShiftFrom_eq_of_independent_local E j _ x y hord hfree]
  | primary r0 =>
      dsimp only
      let l := primaryLead (G.primary r0)
      let sl := flagFirstIndex (F.coefficient l)
      let r := flagFirstIndex (F.coefficient i - F.coefficient l)
      obtain ⟨_, _, hssl, _, hrs⟩ := inner_retirement_order_local hmodel G hc
      by_cases hp0 : j ≤ min l.val r
      · rw [ite_eq_left hp0]
        have hjs : j ≤ s := by
          by_cases hsl : s < l.val
          · exact le_trans hp0 (le_trans (min_le_right _ _) (le_of_eq (hrs hsl)))
          · exact le_trans hp0 (le_trans (min_le_left _ _) (Nat.le_of_not_lt hsl))
        have hout : outerLeadLog hmodel G x = outerLeadLog hmodel G y := by
          unfold outerLeadLog
          rw [nodeScaleLog_eq_of_independent E i j hjs x y hord hfree]
        have hc0 : chartClock0Val G x = chartClock0Val G y := by
          apply clock0Val_eq_of_independent G j _ x y hord hfree
          rw [hc]
          exact le_trans hp0 (min_le_left _ _)
        rw [hout, hord]
        apply finsum_congr
        intro p
        apply congrArg ((binBump _ : ℂ) * ·)
        apply Finset.sum_congr rfl; intro π _
        apply Finset.sum_congr rfl; intro γ _
        apply Finset.sum_congr rfl; intro δ _
        refine congrArg₂ (· * ·) ?_
          (paramExtract_eq_of_independent_local P _ _ j hj _ x y hord hfree hc0)
        rw [flagShiftFrom_eq_of_independent_local E j _ x y hord hfree]
      · rw [ite_eq_right hp0]
        by_cases hls : l.val < j ∧ j ≤ s
        · rw [ite_eq_left hls]
          have hout : outerLeadLog hmodel G x = outerLeadLog hmodel G y := by
            unfold outerLeadLog
            rw [nodeScaleLog_eq_of_independent E i j hls.2 x y hord hfree]
          have hin : innerLeadLog G r0 x = innerLeadLog G r0 y := by
            unfold innerLeadLog
            dsimp only
            rw [nodeScaleLog_eq_of_independent E l j (le_trans hls.2 hssl) x y hord hfree]
          rw [hout, hin, hord]
          apply finsum_congr; intro p
          apply congrArg ((binBump _ : ℂ) * ·)
          apply finsum_congr; intro p'
          apply congrArg ((binBump _ : ℂ) * ·)
          apply Finset.sum_congr rfl; intro π _
          apply Finset.sum_congr rfl; intro γ _
          apply Finset.sum_congr rfl; intro δ _
          refine congrArg₂ (· * ·) ?_
            (paramExtract_eq_of_independent_local P _ _ j hj _ x y hord hfree rfl)
          rw [flagShiftFrom_eq_of_independent_local E j _ x y hord hfree]
        · rw [ite_eq_right hls]
          by_cases hjl : j ≤ l.val
          · rw [ite_eq_left hjl]
            have hc0 : chartClock0Val G x = chartClock0Val G y := by
              apply clock0Val_eq_of_independent G j _ x y hord hfree
              rw [hc]
              exact hjl
            rw [hord]
            apply Finset.sum_congr rfl; intro π _
            apply Finset.sum_congr rfl; intro γ _
            apply Finset.sum_congr rfl; intro δ _
            refine congrArg₂ (· * ·) ?_
              (paramExtract_eq_of_independent_local P _ _ j hj _ x y hord hfree hc0)
            rw [flagShiftFrom_eq_of_independent_local E j _ x y hord hfree]
          · rw [ite_eq_right hjl]
            by_cases hjsl : j ≤ sl
            · rw [ite_eq_left hjsl]
              have hin : innerLeadLog G r0 x = innerLeadLog G r0 y := by
                unfold innerLeadLog
                dsimp only
                rw [nodeScaleLog_eq_of_independent E l j hjsl x y hord hfree]
              rw [hin, hord]
              apply finsum_congr; intro p'
              apply congrArg ((binBump _ : ℂ) * ·)
              apply Finset.sum_congr rfl; intro π _
              apply Finset.sum_congr rfl; intro γ _
              apply Finset.sum_congr rfl; intro δ _
              refine congrArg₂ (· * ·) ?_
                (paramExtract_eq_of_independent_local P _ _ j hj _ x y hord hfree rfl)
              rw [flagShiftFrom_eq_of_independent_local E j _ x y hord hfree]
            · rw [ite_eq_right hjsl]
              rw [hord]
              apply Finset.sum_congr rfl; intro π _
              apply Finset.sum_congr rfl; intro γ _
              apply Finset.sum_congr rfl; intro δ _
              refine congrArg₂ (· * ·) ?_
                (paramExtract_eq_of_independent_local P _ _ j hj _ x y hord hfree rfl)
              rw [flagShiftFrom_eq_of_independent_local E j _ x y hord hfree]

/-- The raw domain of a prefix label after the outer leading node: the prefix domain with the
ordinary part in the ordinary ball of the plan rooms (`additivePrefixOrdRoom`). Every input of a raw
evaluation then keeps the fixed margin `ρ` inside the ordinary domain `additiveGeomOrdDomain =
ball (2ρ)` of the geometric presentation, which the ball estimate of the prefix value needs on
arbitrary controlled families. Source: `07-regular.tex:459–509,528–557`; `06-additive.tex:1385–1434`. -/
def additivePrefixRawDomain (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (sign : Bool) (j : ℕ) : Set (ComplexSpace (n + k)) :=
  additivePrefixDomain hmodel X G sign j ∩
    {x | complexOrdinaryPart x ∈ Metric.ball (complexify b) (additiveOrdRadius X G)}

theorem isOpen_additivePrefixRawDomain (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (sign : Bool) (j : ℕ) :
    IsOpen (additivePrefixRawDomain hmodel X G sign j) :=
  (isOpen_additivePrefixDomain hmodel X G sign j).inter
    (Metric.isOpen_ball.preimage continuous_complexOrdinaryPart_local)

theorem contDiffOn_additivePrefixValue_rawDomain (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (j : ℕ) (hj : j ≤ m) (α : Space j) :
    ContDiffOn ℝ (⊤ : ℕ∞) (additivePrefixValue hmodel X G word sign j hj α)
      (additivePrefixRawDomain hmodel X G sign j) :=
  (contDiffOn_additivePrefixValue hmodel X G word sign j hj α).mono Set.inter_subset_left

def additivePrefixRaw (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (α : PacketLabel m) :
    LiftedFunction (FlagLift F) (n + k) :=
  if _h : α.1.val ≤ (additiveOuterLeadNode hmodel G).val then
    additiveCentral X (additiveChartData G) word
  else
    { Representative := FlagLift F
      tag := id
      domain := fun _ => additivePrefixRawDomain hmodel X G sign α.1.val
      domain_open := fun _ => isOpen_additivePrefixRawDomain hmodel X G sign α.1.val
      value := fun _ =>
        additivePrefixValue hmodel X G word sign α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2
      smooth := fun _ =>
        contDiffOn_additivePrefixValue_rawDomain hmodel X G word sign α.1.val
          (Nat.lt_succ_iff.mp α.1.isLt) α.2
      overlap := fun _ _ _ _ _ => rfl }

theorem additivePrefixRaw_independent (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (word : List (Fin a)) (sign : Bool) (α : PacketLabel m) :
    (additivePrefixRaw hmodel X G word sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  unfold additivePrefixRaw
  split_ifs with hle
  · exact additiveCentral_independent_le_lead hmodel X G word hle
  · intro _ x y _ _ hord hfree
    exact additivePrefixValue_independent hmodel X G word sign α.1.val
      (Nat.lt_succ_iff.mp α.1.isLt) α.2 x y (funext hord) hfree

/-! ### Plan side weight and prefix data assembly -/

def dominanceSideWeight (ν : Space m) (j : Fin m) : ℝ :=
  2 + 4 * ∑ l : Fin m, |if l = j then 0 else ν l / ν j|

def innerSideWeightAux (hmodel : IsAdditiveModel model) (G : PrimitiveFlagMap model D) :
    ∀ (e : ClockExpression D G.primaryCount G.primary), G.clockExpression 0 = e → ℝ
  | .primary r0, hc =>
      let P0 := G.primary r0
      have hdiff_pos := (inner_retirement_order_local hmodel G hc).2.1
      dominanceSideWeight P0.coefficient (primaryLead P0) +
        dominanceSideWeight
          (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead P0))
          ⟨flagFirstIndex
            (F.coefficient (additiveOuterLeadNode hmodel G) - F.coefficient (primaryLead P0)),
            flagFirstIndex_lt_of_pos_local hdiff_pos⟩
  | .ordinary _, _ => 0

def depNodeSideWeightAux (F : FlagSignature m k) (u : Fin m) : ℝ := by
  classical
  exact if hu : u ∉ Set.range F.freeNode then
    dominanceSideWeight (F.coefficient u)
      ⟨flagFirstIndex (F.coefficient u),
        flagFirstIndex_lt_of_pos_local (dependent_coeff_pos_local hu).1⟩
  else 0

/-- The exponent mass of the additive prefix geometry: the presentation exponents and the shift of
the charge base. -/
def additivePrefixExponentMass (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) : ℝ :=
  (∑ t : Fin (5 + 6 * m), ∑ l : Fin m, |additiveGeomExponent hmodel X G t l|) +
    ∑ u : Fin m, |chargeBaseShift hmodel G u|

theorem additivePrefixExponentMass_nonneg (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) :
    0 ≤ additivePrefixExponentMass hmodel X G := by
  unfold additivePrefixExponentMass
  have h1 : 0 ≤ ∑ t : Fin (5 + 6 * m), ∑ l : Fin m, |additiveGeomExponent hmodel X G t l| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ u : Fin m, |chargeBaseShift hmodel G u| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

/-- The Cauchy count of one extracted term of a transition of the additive prefix presentation:
the term with the prefactor shift `ν` is extracted at the label `t.prefixValues - ν|_j` with cutoff
`max 0 t.budget + 1 - ν_j`; its count is four times the exponent `matchDegree + transitionDegree + 1`
of `FlagPresentation.extract_transition_bound` there, as `layerTransitionCount`, plus the mass of the
shift, whose later coordinates the dropped monomials carry on the fringe. -/
def additiveTermCount (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (t : TransitionRequest m)
    (ν : Space m) : ℝ :=
  let P := additiveGeomPresentation hmodel X G
  let α' := t.prefixValues - restrictSpacePrefix t.band.val t.band.isLt.le ν
  4 * (((P.matchDegree t.band.val t.band.isLt.le α' : ℕ) : ℝ) +
      ((P.transitionDegree t.band.val t.band.isLt α' (max 0 t.budget + 1 - ν t.band) : ℕ) : ℝ) + 1) +
    ∑ l : Fin m, |ν l|

/-- The Cauchy count of a transition of the additive prefix presentation: the sum of the counts of
the terms it extracts, the unshifted one and one for each prefactor shift of the charge of its label
(`additivePrefixValue`). A sum of terms at least one dominates each of them. -/
def additiveTransitionCount (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (t : TransitionRequest m) : ℝ :=
  let n' := additiveCharge hmodel G t.prefixValues
  additiveTermCount hmodel X G t 0 +
    (∑ π ∈ X.prefactors word t.sign n', ∑ δ : Fin π.2.2.2 → Option (Fin m),
      additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.2.1 δ)) +
    (∑ π ∈ X.boundedPrefactors word t.sign n', ∑ δ : Fin π.2 → Option (Fin m),
      additiveTermCount hmodel X G t (boundedPrefactorShift hmodel X G n' π.1 δ)) +
    (match G.clockExpression 0 with
      | .primary r0 => ∑ π ∈ X.prefactors word t.sign n', ∑ γ : Fin π.2.2.1 → Option (Fin m),
          ∑ δ : Fin π.2.2.2 → Option (Fin m),
            additiveTermCount hmodel X G t (largePrefactorShift hmodel X G r0 n' π γ δ)
      | .ordinary _ => 0)

/-- The dominance part of the additive plan side weight: the presentation, outer, charge, inner and
dependent-node dominance ratios, as in the first terms of `additivePrefixSideWeight`. -/
def additivePrefixDominanceWeight (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) : ℝ :=
  let P := additiveGeomPresentation hmodel X G
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  let wPres : ℝ := ∑ t : Fin P.count,
    dominanceSideWeight (P.exponent t)
      ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩
  let wOuter : ℝ := dominanceSideWeight P1.coefficient i
  let wCharge : ℝ := dominanceSideWeight (chargeBaseShift hmodel G) i
  let wInner : ℝ := innerSideWeightAux hmodel G (G.clockExpression 0) rfl
  let wDep : ℝ := ∑ u : Fin m, depNodeSideWeightAux F u
  wPres + wOuter + wCharge + wInner + wDep

/-- The side weight the additive plans reserve for the transition budgets, as
`layerBudgetSideWeight`: on the fringe of a band the later nodes take only a fraction of the
current scale small against every requested budget, derivative order and prefix mass, times the
dominance ratios and the exponent mass. The source chooses the side weight after the request
(`02-flags.tex:602–615`); `07-regular.tex:449–476`; `06-additive.tex:1300–1434`. -/
def additivePrefixBudgetSideWeight (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (W : PacketRequest m n k b) : ℝ :=
  (2 + 2 * maxTransitionBudget_local W) * (1 + (maxDerivativeLength_local W : ℝ)) *
    (1 + maxPrefixMass_local W) * ((m : ℝ) + 3) *
    (16 + additivePrefixDominanceWeight hmodel X G + additivePrefixExponentMass hmodel X G)

/-- The side weight the additive plans reserve for the Cauchy counts of their transitions, as
`layerTransitionSideWeight` (`07-regular.tex:449–476`; `06-additive.tex:1300–1434`). -/
def additivePrefixTransitionSideWeight (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (W : PacketRequest m n k b) : ℝ :=
  4 * (1 + W.transitions.foldr (fun t s => max (additiveTransitionCount hmodel X G word t) s) 0) *
    (1 + additivePrefixExponentMass hmodel X G)

theorem additivePrefixTransitionSideWeight_nonneg (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (W : PacketRequest m n k b) : 0 ≤ additivePrefixTransitionSideWeight hmodel X G word W := by
  unfold additivePrefixTransitionSideWeight
  have := additivePrefixExponentMass_nonneg hmodel X G
  have h1 : 0 ≤ W.transitions.foldr
      (fun t s => max (additiveTransitionCount hmodel X G word t) s) 0 := by
    generalize W.transitions = l
    induction l with
    | nil => exact le_rfl
    | cons t l ih => exact ih.trans (le_max_right _ _)
  positivity

def additivePrefixSideWeight (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (W : PacketRequest m n k b) : ℝ :=
  let P := additiveGeomPresentation hmodel X G
  let P1 := G.primary (additiveOuterPrimaryIndex hmodel G)
  let i := additiveOuterLeadNode hmodel G
  let wPres : ℝ := ∑ t : Fin P.count,
    dominanceSideWeight (P.exponent t)
      ⟨flagFirstIndex (P.exponent t), flagFirstIndex_lt_of_pos_local (P.exponent_positive t)⟩
  let wOuter : ℝ := dominanceSideWeight P1.coefficient i
  let wCharge : ℝ := dominanceSideWeight (chargeBaseShift hmodel G) i
  let wInner : ℝ := innerSideWeightAux hmodel G (G.clockExpression 0) rfl
  let wDep : ℝ := ∑ u : Fin m, depNodeSideWeightAux F u
  16 + wPres + wOuter + wCharge + wInner + wDep +
    maxTransitionBudget_local W + maxPrefixMass_local W + (maxDerivativeLength_local W : ℝ) +
    additivePrefixBudgetSideWeight hmodel X G W + additivePrefixTransitionSideWeight hmodel X G word W

/-! ### Retained child exponents -/

/-- The geometric exponent monoid: the additive closure of the positive exponents of the
geometric presentation of the small arguments (`Θ_Q`, `Θ_q`, the five analytic generators).
Source: `06-additive.tex:1253–1269,1420–1430`. -/
def additiveGeomShifts (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) : Set (Retest.FlagExponent m) :=
  (AddSubmonoid.closure
    (Set.range fun t => exponentOfCoordinates m (additiveGeomExponent hmodel X G t)) :
      Set (Retest.FlagExponent m))

/-- The prefactor translations of the prefix values: at each charge the bounded and the large
prefactor shifts, with their logarithmic choices; the large shifts at the inner primary
`G.clockExpression 0 = .primary r0` (the only one the prefix values use).
Source: `06-additive.tex:1420–1430`. -/
def additivePrefactorShifts (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) : Set (Retest.FlagExponent m) :=
  {ν | ∃ (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ) (δ : Fin π.2.2.2 → Option (Fin m)),
      π ∈ X.prefactors word sign n' ∧
      ν = exponentOfCoordinates m (boundedPrefactorShift hmodel X G n' π.2.1 δ)} ∪
  {ν | ∃ (sign : Bool) (n' : ℕ) (π : ℤ × ℕ) (δ : Fin π.2 → Option (Fin m)),
      π ∈ X.boundedPrefactors word sign n' ∧
      ν = exponentOfCoordinates m (boundedPrefactorShift hmodel X G n' π.1 δ)} ∪
  {ν | ∃ (r0 : Fin G.primaryCount) (sign : Bool) (n' : ℕ) (π : ℤ × ℤ × ℕ × ℕ)
      (γ : Fin π.2.2.1 → Option (Fin m)) (δ : Fin π.2.2.2 → Option (Fin m)),
      G.clockExpression 0 = .primary r0 ∧ π ∈ X.prefactors word sign n' ∧
      ν = exponentOfCoordinates m (largePrefactorShift hmodel X G r0 n' π γ δ)}

/-- The retained child exponents of the additive prefix data: the geometric monoid and its
translates by the prefactor shifts. Source: `03-separation.tex:62–76`; `06-additive.tex:1420–1430`. -/
def additivePrefixShifts (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) : Set (Retest.FlagExponent m) :=
  additiveGeomShifts hmodel X G ∪ (additivePrefactorShifts hmodel X G word + additiveGeomShifts hmodel X G)

end PrefixConstruction

end Hilbert16.AdditiveA
