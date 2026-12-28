import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastEndpointAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastFalseAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.FastInverseRatioBound
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueAnalyticWide
import Hilbert16.MixedLayers.Weighted.Pending.FastTrueBoundFixed
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJetAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastWideRoomOpen
import Hilbert16.MixedLayers.Weighted.PoleDefs
/-!
# Analyticity of the fast-damping presentation values

Source: `08-mixed.tex:664–675,791–815,1007–1137`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof structure. Stage `false`: `fastBaseValueAt_false_analytic_joint` (normal convergence of the cutoff-chart layer
series). Stage `true`: `fastBaseValueAt_true_analytic_joint` with the holomorphic endpoint coefficients of the constants
(`fastConstants_endpoint_analytic`). -/
/-- The presentation values at a free coefficient point are holomorphic jointly in the small arguments, the
ordinary point and the coefficient point on the joint wide rooms: on stage `false` the layer series of the cutoff
charts converge normally (graph majorants; the meromorphic bounds of the library at the positive pole margin of a
point of the chart domain); on stage `true` the full charts are holomorphic at infinite ratio on the small damping
disks, so their inverse-ratio Taylor coefficients are holomorphic. Source: `08-mixed.tex:664–675,791–815,1007–1137`. -/
theorem fastBaseValueAt_analytic_joint {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (s : Bool) (p : ℤ) :
    AnalyticOnNhd ℂ (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν s p q.1 q.2)
      (fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν s p) := by
  cases s with
  | false => exact fastBaseValueAt_false_analytic_joint g Φ κ ν p
  | true => exact fastBaseValueAt_true_analytic_joint g Φ κ ν p (fastConstants_endpoint_analytic κ)

/-- The word jets of the presentation values are holomorphic on the wide rooms: the shifted values are holomorphic
on a neighbourhood of `room × {0}` (the joint wide room is open and the zero shift fixes the small arguments), and jets
of holomorphic functions in a parameter are holomorphic. Source: `08-mixed.tex:664–675,1130–1135`. -/
theorem fastValue_analytic_wide {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (s : Bool) (p : ℤ) :
    AnalyticOnNhd ℂ (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν s p)
      (fastPresWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν s p) :=
  (fastValue_analytic_of_joint g (fastChartData A) Φ word κ.cutoff κ.gevrey ν s p
    (fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν s p)
    (fastBaseValueAt_analytic_joint g Φ κ ν s p)).mono
    (fun y hy => ⟨mem_fastJointWideRoom_of_wide g (fastChartData A) Φ _ _ _ _ _ ν s p hy, hy.1⟩)

/- Proof structure. The inverse ratio is bounded on the stated set (`fastPoleRatio_inv_le`), and for a
fixed charge and bin the value is bounded where the inverse ratio is (`fastBaseValueAt_true_bound_of_inv_le`, the
coefficient point free: a finite sum over the fixed truncation degree with the Gevrey majorants
of the constants). -/
/-- For a fixed charge and bin after the bin transition, the presentation value at a free coefficient point is bounded
where the coefficient point lies in twice the room radii, the small arguments in twice the slot polydisc and the ratio
unit clears the room's floor. Source: `08-mixed.tex:664–675,1073–1137,1175–1183`. -/
theorem fastBaseValueAt_true_bounded {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    ∃ M : ℝ, ∀ (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S),
      ‖fastAmplitudes pt‖ ≤ 2 * κ.amplitude →
      ‖pt.2.2.1‖ < 2 * κ.state →
      ‖pt.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter →
      (∀ t, ‖y.1 t‖ < 2 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p y pt‖ ≤ M := by
  obtain ⟨H, -, hH⟩ := fastPoleRatio_inv_le g Φ κ
  obtain ⟨M, hM⟩ := fastBaseValueAt_true_bound_of_inv_le g Φ κ ν p H
  exact ⟨M, fun y pt hamp hst hpar hslot hunit =>
    hM y pt hamp hst hpar (fun t => (hslot t).le) (hH y hslot hunit)⟩

end Hilbert16.MixedLayers
