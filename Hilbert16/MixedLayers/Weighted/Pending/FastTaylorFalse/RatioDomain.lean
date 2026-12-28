import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.Pending.ComparableFlagFacts
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.LayerRawDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The ratio unit is analytic on the domain of the chart extension: a constant times the exponential of a linear
combination of analytic backgrounds. -/
private theorem ratioDomain_unit_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) :
    AnalyticOnNhd ℂ (g.ratioUnit (fastExtension D)) (fastExtension D).domain := by
  intro w hw
  unfold MixedUnbalancedGeometry.ratioUnit
  have hLead : AnalyticAt ℂ (fun z => (fastExtension D).background z (g.leadingNode 1)) w :=
    (fastExtension D).background_analytic (g.leadingNode 1) w hw
  have hOther : AnalyticAt ℂ
      (fun z => (fastExtension D).background z (g.leadingNode (otherMixedClock 1))) w :=
    (fastExtension D).background_analytic (g.leadingNode (otherMixedClock 1)) w hw
  have hRatio : AnalyticAt ℂ (fun z => (fastExtension D).background z g.ratioNode) w :=
    (fastExtension D).background_analytic g.ratioNode w hw
  exact analyticAt_const.mul (analyticAt_cexp.comp ((hLead.sub hOther).sub hRatio))

/-- The regular set of the retained ratio is open: nonvanishing of one coordinate and of an affine function of the
coordinates with constant coefficients. -/
private theorem ratioDomain_isOpen_regular {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) :
    IsOpen {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n |
      (fastPoleRatio g (fastExtension D)).Regular y} := by
  have hinv : Continuous fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      y.1 (fastPoleRatio g (fastExtension D)).inverseSlot :=
    (continuous_apply _).comp continuous_fst
  have hden : Continuous fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t 0 * y.1 t := by
    fun_prop
  have hz : Continuous fun _ : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n => (0 : ℂ) :=
    continuous_const
  exact (isOpen_ne_fun hinv hz).inter (isOpen_ne_fun hden hz)

/-- On a set of points whose ordinary part lies in the chart domain and whose ratio is regular, the retained ratio is
analytic. The numerator and denominator corrections are constant in the ordinary point. -/
private theorem ratioDomain_analytic {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1)
    (V : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S))
    (hV : ∀ q ∈ V, q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
      (fastPoleRatio g (fastExtension D)).Regular q.1) :
    AnalyticOnNhd ℂ (fun q => (fastPoleRatio g (fastExtension D)).value q.1) V := by
  have hOrd : ∀ q ∈ V, q.1.2 ∈ (fastExtension D).domain := fun q hq => (hV q hq).1.1.1.1
  have hπord : AnalyticOnNhd ℂ (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S => q.1.2) V :=
    ((ContinuousLinearMap.snd ℂ (Fin (Fintype.card (FastSlotIndex g)) → ℂ) (ComplexSpace n)).comp
      (ContinuousLinearMap.fst ℂ ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n)
        (MixedCoefficientPoint S))).analyticOnNhd V
  have hslot : ∀ t : Fin (Fintype.card (FastSlotIndex g)), AnalyticOnNhd ℂ (fun q :
      ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S => q.1.1 t) V :=
    fun t => ((ContinuousLinearMap.proj t).comp
      ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.fst ℂ _ _))).analyticOnNhd V
  have hunit : AnalyticOnNhd ℂ (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S => g.ratioUnit (fastExtension D) q.1.2) V :=
    (ratioDomain_unit_analytic g).comp hπord (fun q hq => hOrd q hq)
  have hnum : AnalyticOnNhd ℂ (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S =>
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t 0 * q.1.1 t) V :=
    analyticOnNhd_const.add
      (Finset.analyticOnNhd_fun_sum Finset.univ fun t _ => analyticOnNhd_const.mul (hslot t))
  have hden : AnalyticOnNhd ℂ (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S =>
      1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t 0 * q.1.1 t) V :=
    analyticOnNhd_const.add
      (Finset.analyticOnNhd_fun_sum Finset.univ fun t _ => analyticOnNhd_const.mul (hslot t))
  have hdenProd : AnalyticOnNhd ℂ (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      MixedCoefficientPoint S =>
      q.1.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
        (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t 0 * q.1.1 t)) V :=
    (hslot _).mul hden
  have hne : ∀ q ∈ V, q.1.1 (fastPoleRatio g (fastExtension D)).inverseSlot *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).denominator t 0 * q.1.1 t) ≠ 0 :=
    fun q hq => mul_ne_zero (hV q hq).2.1 (hV q hq).2.2
  exact (hunit.mul hnum).div hdenProd hne

/-- The retained ratio is analytic on its regular ordinary domain with a free coefficient point.
The regularity factors are a coordinate and a finite affine sum with constant theta coefficients,
so their nonzero sets are open. Intersect these with the open ordinary domain. As in the proof of `analyticOnNhd_poleRatio_on_wide` in `FastFalseAnalyticWide`, replacing its wide-room premise
by the two displayed premises. Backgrounds are analytic on the ordinary domain; numerator and
denominator corrections are affine; regularity makes the denominator nonzero.
Source: `08-mixed.tex:105–127,664–675`. -/
theorem fastTaylorFalse_ratio_domain {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) :
    let U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        MixedCoefficientPoint S) :=
      {q | q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
        (fastPoleRatio g (fastExtension D)).Regular q.1}
    IsOpen U ∧ AnalyticOnNhd ℂ (fun q => (fastPoleRatio g (fastExtension D)).value q.1) U := by
  dsimp only
  refine ⟨?_, ?_⟩
  · exact ((isOpen_mixedChartData_ordinaryDomain (fastChartData A)).preimage
      (continuous_snd.comp continuous_fst)).inter
      ((ratioDomain_isOpen_regular g).preimage continuous_fst)
  · exact ratioDomain_analytic g _ fun q hq => hq

end Hilbert16.MixedLayers
