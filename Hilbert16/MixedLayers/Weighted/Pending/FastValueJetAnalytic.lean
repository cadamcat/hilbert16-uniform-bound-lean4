import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastSlotShiftZero
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The word jets of the presentation values are holomorphic at the points whose own coefficient point lies in an open
set on which the value at a free coefficient point is holomorphic. Source: `08-mixed.tex:664–675,1130–1135`. -/
theorem fastValue_analytic_of_joint {A : PrimitiveFlagMap (.mixed S C) D} {d : Fin 2} (g : MixedUnbalancedGeometry A d)
    {E : FlagChartExtension D} (Y : MixedChartData A E) (Φ : MixedFastChartLibrary S) (word : List (Fin a))
    (ε ε' ν : ℝ) (stage : Bool) (p : ℤ)
    {U : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) × MixedCoefficientPoint S)}
    (hU : IsOpen U) (hF : AnalyticOnNhd ℂ (fun q => fastBaseValueAt g E Φ ε ε' ν stage p q.1 q.2) U) :
    AnalyticOnNhd ℂ (fastValue g Y Φ word ε ε' ν stage p)
      {y | (y, fastCoefficientPoint Y y.2) ∈ U ∧ y.2 ∈ Y.ordinaryDomain} := by
  let V : Set (((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
      ((ℂ × ℂ) × MixedCoefficientPoint S)) :=
    {q | q.1.2 ∈ Y.ordinaryDomain ∧
      ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
        fastCoefficientPoint Y q.1.2 + q.2.2) ∈ U}
  have hJoint := analyticOnNhd_fastValueShift g Y Φ ε ε' ν stage p hU hF
  have hV : IsOpen V ∧
      AnalyticOnNhd ℂ (fun q => fastValueShift g Y Φ ε ε' ν stage p q.1 q.2) V := by
    simpa only [V] using hJoint
  have hJet : AnalyticOnNhd ℂ
      (fun q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
          ((ℂ × ℂ) × MixedCoefficientPoint S) =>
        mixedOutputJet C (fun v => fastValueShift g Y Φ ε ε' ν stage p q.1 v) word q.2) V :=
    analyticOnNhd_mixedOutputJet_param C word hV.1 hV.2
  have hEmbed : AnalyticOnNhd ℂ
      (fun y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n =>
        (y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)))
      {y | (y, fastCoefficientPoint Y y.2) ∈ U ∧ y.2 ∈ Y.ordinaryDomain} := by
    intro y hy
    exact analyticAt_id.prod analyticAt_const
  have hMaps : ∀ y ∈
      {y | (y, fastCoefficientPoint Y y.2) ∈ U ∧ y.2 ∈ Y.ordinaryDomain},
      (y, (0 : (ℂ × ℂ) × MixedCoefficientPoint S)) ∈ V := by
    intro y hy
    simpa [V, fastSlotShift_zero, add_zero] using And.symm hy
  have hPull := hJet.comp hEmbed hMaps
  change AnalyticOnNhd ℂ (fastValue g Y Φ word ε ε' ν stage p)
    {y | (y, fastCoefficientPoint Y y.2) ∈ U ∧ y.2 ∈ Y.ordinaryDomain} at hPull
  exact hPull

end Hilbert16.MixedLayers
