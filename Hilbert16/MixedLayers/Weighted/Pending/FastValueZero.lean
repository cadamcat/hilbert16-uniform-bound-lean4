import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- Source: `08-mixed.tex:1138–1183,1366–1408`. -/
theorem fastPreChart_value_zero {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (s : Bool) (p : ℤ),
      ν ∉ fastChargeSet →
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
              (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν s p)
              (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν s p)
              (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν s p)
              (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν s p)
                (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν s p))).value =
          0 := by
  intro ν hν s p hνnot
  have hnoNat : ¬ ∃ j : ℕ, (j : ℝ) = ν := by
    rintro ⟨j, hj⟩
    exact hνnot ⟨j, hj⟩
  have hjet (L : List (Fin a)) :
      mixedOutputJet C (fun _ : (ℂ × ℂ) × MixedCoefficientPoint S => (0 : ℂ)) L = fun _ => 0 := by
    induction L with
    | nil => rfl
    | cons j L ih =>
        funext z
        simp [mixedOutputJet, ih]
  have hvalue : fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν s p = 0 := by
    funext y
    have hshift :
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν s p y = fun _ => 0 := by
      funext v
      simp [fastValueShift, fastBaseValueAt, hnoNat]
    change mixedOutputJet C (fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν s p y)
      word 0 = 0
    rw [hshift]
    exact congrFun (hjet word) 0
  change fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν s p = 0
  exact hvalue

end Hilbert16.MixedLayers
