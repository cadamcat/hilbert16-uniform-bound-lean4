import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.GeometricGevreyDefs
import Hilbert16.MixedLayers.RetainedMeromorphicDefs
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallActualSumDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallCoefficientBounds
import Hilbert16.MixedLayers.SmallCostDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallNormalDefs
import Hilbert16.MixedLayers.SmallOptimalReplacement
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.SmallPresentation
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# Data of the small-damping pre-chart

The analytic inputs of the small-damping producer (the retained residue calculus and its scalar
estimates, bundled), and the constants of its pre-chart: the inner chart radius, the box of ordinary
inputs, the charge-cutoff and truncation fractions, the slot radius and the final-bin constant. The chart
extension and ordinary chart data are those of `FastPreChartData` (`fastExtension`, `fastChartData`); all
presentation data are the explicit formulas of `SmallPresentation` at these constants.
Source: `08-mixed.tex:519–770,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The analytic inputs of the small-damping producer: the retained residue calculus, the rate data, the
cost, disk and coefficient controls, the normal coefficients, the charge functions, the regular components,
the actual normal sums, the optimal replacement and the retained meromorphic control, all at the room
factor `64 · mixedContourBase`. Source: `08-mixed.tex:519–770`. -/
structure MixedSmallInputs {S : MixedSpec} (G : MixedTreeCoefficients S) where
  /-- Source: `08-mixed.tex:529–553`. -/
  residues : MixedSmallResidueCalculus
  /-- Source: `08-mixed.tex:349–358`. -/
  rates : MixedSmallRateData S
  /-- Source: `08-mixed.tex:349–358,536–553`. -/
  costs : MixedSmallCostControl S
  /-- Source: `08-mixed.tex:737–746`. -/
  disks : MixedSmallDiskControl S
  /-- Source: `08-mixed.tex:546–565,737–746`. -/
  coefficients : MixedSmallCoefficientBounds S
  /-- Source: `08-mixed.tex:737–753`. -/
  normal : MixedSmallNormalCoefficients G (64 * mixedContourBase (mixedRoomData S))
  /-- Source: `08-mixed.tex:691–705,737–768`. -/
  charges : MixedSmallChargeFunctions G (64 * mixedContourBase (mixedRoomData S))
  /-- Source: `08-mixed.tex:529–565,724–768`. -/
  components : MixedSmallRegularComponents S
  /-- Source: `08-mixed.tex:691–705,724–768`. -/
  actual : MixedSmallNormalActual G (64 * mixedContourBase (mixedRoomData S))
  /-- Source: `08-mixed.tex:755–768,1166–1183`. -/
  optimal : MixedSmallOptimalReplacement G (64 * mixedContourBase (mixedRoomData S))
  /-- Source: `08-mixed.tex:529–675`. -/
  meromorphic : MixedRetainedMeromorphicControl S

/-- The constants of the small-damping pre-chart.
Source: `08-mixed.tex:525–553,677–770,1138–1155,1166–1183,1206–1210`. -/
structure MixedSmallConstants {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 0)
    (G : MixedTreeCoefficients S) where
  /-- The inner ordinary chart radius. -/
  radius : ℝ
  radius_pos : 0 < radius
  ball_inside : Metric.ball (fun j => (b j : ℂ)) (4 * radius) ⊆ (fastChartData A).ordinaryDomain
  /-- The box of ordinary inputs. -/
  box : Set (ComplexSpace n)
  box_open : IsOpen box
  germ_mem_box : (fun j => (b j : ℂ)) ∈ box
  box_sub : box ⊆ ((fastChartData A).restrict radius radius_pos).ordinaryDomain ∩
    Metric.ball (fun j => (b j : ℂ)) radius
  /-- The box keeps the margin `radius / 2` to the inner chart ball. Source: `08-mixed.tex:1233–1243`. -/
  box_inner : box ⊆ Metric.ball (fun j => (b j : ℂ)) (radius / 2)
  /-- The clock ordinary parts are nearly real on the box: they are real at real points and the box is a small
  neighbourhood of the real germ. Test ordinary points are only known to lie in the box, so the polygon margin of the
  clocks at far fringe points (signed imaginary parts) rests on this bound. Source: `08-mixed.tex:455–458,1233–1243`. -/
  clock_im_small : ∀ w ∈ box, ∀ j : Fin 2, |(((fastChartData A).clock j).value w).im| ≤ 1 / 8
  /-- A bound of the backgrounds on the box. -/
  backgroundBound : ℝ
  box_background : ∀ w ∈ box, ∀ l, ‖(fastExtension D).background w l‖ ≤ backgroundBound
  /-- The same bound on the doubled closed chart ball. -/
  ball_background : ∀ w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * radius), ∀ l,
    ‖(fastExtension D).background w l‖ ≤ backgroundBound
  /-- The charge-cutoff fraction `ε` of the moving cutoff `B ≲ ε |Z_k|`, small against the ratio unit on the box,
  so that the retained slopes satisfy `|B h| ≤ 1/4` on the bins. Source: `08-mixed.tex:525–553`. -/
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  cutoff_small : 4096 * cutoff ≤ g.leadingCoeff 0 / g.leadingCoeff 1 * Real.exp (-3 * backgroundBound)
  /-- The truncation fraction of the optimal polynomials in `h = 1/C`. -/
  gevrey : ℝ
  gevrey_pos : 0 < gevrey
  /-- The truncation degrees `⌊gevrey 2^p⌋` of the bins stay inside the frozen-degree budget of the optimal
  replacement (`MixedSmallOptimalReplacement.frozen`, upper budget `geometricGevreyCutoff` of the ratio radius and
  the geometric mass ratio), with the inverse ratio of the box at most `exp (3 B) A_R / A_P` times the inverse ratio
  scale. Source: `08-mixed.tex:755–768,1166–1183,1206–1210`. -/
  gevrey_small : 64 * gevrey * Real.exp (3 * backgroundBound) ≤
    g.leadingCoeff 0 / g.leadingCoeff 1 * geometricGevreyCutoff (mixedSmallRatioRadius S) G.ratio
  /-- The slot radius of the rooms. -/
  slot : ℝ
  slot_pos : 0 < slot
  slot_le : slot ≤ 1 / 16
  /-- The slot radius is small against the correction coefficients of both clocks, so the two correction
  factors stay within `1/4` of one on twice the slot polydisc. -/
  slot_small : slot * (1 + ∑ s : FastSlotIndex g,
    (‖fastThetaCoeff g 0 s.1‖ + ‖fastThetaCoeff g 1 s.1‖)) ≤ 1 / 8
  /-- The coefficient points of the doubled chart ball lie in the coefficient room of the presentations.
  Source: `08-mixed.tex:306–325,737–753,1138–1155`. -/
  coefficient_cover : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * radius),
    fastCoefficientPoint (fastChartData A) w ∈ smallCoefficientRoom G
  /-- The final-bin constant. -/
  finalConstant : ℝ
  finalConstant_pos : 0 < finalConstant
  /-- From the first band without bins on, at an actual charge (a tree charge, or zero), a multi-index matching a
  label has inverse-ratio degree below the final-bin constant times the size of the label's entries before that
  band, so the truncations of all bins from the label's final bin on keep every matched inverse-ratio degree. Off the
  charges the values vanish (`smallValue`), and at arbitrarily small charges the bound fails (a match of inverse
  degree `2N` for the label `N ν` times the first clock row). Source: `08-mixed.tex:1170–1183,1366–1408`. -/
  final_dominates : ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (β : Fin (smallBasePres g (fastChartData A) ν hν).count → ℕ),
    ν ∈ smallChargeSet S → g.retirementNode.val + 1 ≤ j →
    (smallBasePres g (fastChartData A) ν hν).Matches j hj α β →
    (β (fastPoleRatio g (fastExtension D)).inverseSlot : ℝ) + 1 ≤
      finalConstant * (1 + ∑ l : Fin j, if l.val < g.retirementNode.val + 1 then |α l| else 0)

end Hilbert16.MixedLayers
