import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.FastCoefficientData
import Hilbert16.MixedLayers.FastInverseSlopeDisk
import Hilbert16.MixedLayers.FastRecipe
import Hilbert16.MixedLayers.Pending.MixedChartPieces
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.MixedLayers.Weighted.PreChart
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
/-!
# Data of the fast-damping pre-chart

The chart extension and ordinary chart data, and the constants of the fast-damping pre-chart: the
inner chart radius, the box of ordinary inputs, the charge-cutoff and truncation fractions, the slot
and amplitude radii of the rooms and the final-bin constant. All presentation data are the explicit
formulas of `FastPresentationValues` at these constants.
Source: `08-mixed.tex:771–815,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The chart extension used by the fast-damping pre-chart. -/
def fastExtension (D : RealFlagCoordinates F n b) : FlagChartExtension D :=
  Classical.choice (nonempty_flagChartExtension D)

/-- The ordinary chart data used by the fast-damping pre-chart. -/
def fastChartData (A : PrimitiveFlagMap (.mixed S C) D) : MixedChartData A (fastExtension D) :=
  Classical.choice (nonempty_mixedChartData A (fastExtension D))

/-- The side weight the fast presentation needs beyond `2`: four times the ratios of the exponent entries of every
slot at charge one (the charge slot's exponent is a positive multiple of a fixed row, so its ratios do not depend on
the charge). Source: `08-mixed.tex:438–517,1138–1183`. -/
def fastExtraWeight {d : Fin 2} {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A d) : ℝ :=
  4 * ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
    |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| / |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|

theorem fastExtraWeight_nonneg {d : Fin 2} {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A d) :
    0 ≤ fastExtraWeight g := by
  unfold fastExtraWeight
  positivity

/-- The constants of the fast-damping pre-chart.
Source: `08-mixed.tex:791–815,1138–1155,1170–1183,1206–1210`. -/
structure MixedFastConstants {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) where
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
  /-- The box keeps the margin `radius / 2` to the inner chart ball, so complex balls of radius at most `radius / 2`
  about box points stay in that ball: common boxes have positive distance to the larger analytic domains, and the
  constants do not depend on when a test returns near its germ. Source: `08-mixed.tex:1233–1243`. -/
  box_inner : box ⊆ Metric.ball (fun j => (b j : ℂ)) (radius / 2)
  /-- A bound of the backgrounds on the box. -/
  backgroundBound : ℝ
  box_background : ∀ w ∈ box, ∀ l, ‖(fastExtension D).background w l‖ ≤ backgroundBound
  /-- The same bound on the doubled closed chart ball. -/
  ball_background : ∀ w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * radius), ∀ l,
    ‖(fastExtension D).background w l‖ ≤ backgroundBound
  /-- The charge-cutoff fraction `ε`, small against the ratio unit on the box. -/
  cutoff : ℝ
  cutoff_pos : 0 < cutoff
  cutoff_small : 4096 * cutoff ≤ g.leadingCoeff 1 / g.leadingCoeff 0 * Real.exp (-3 * backgroundBound)
  /-- The inverse-ratio truncation fraction. -/
  gevrey : ℝ
  gevrey_pos : 0 < gevrey
  /-- The slot radius of the rooms. -/
  slot : ℝ
  slot_pos : 0 < slot
  slot_le : slot ≤ 1 / 16
  /-- The slot radius is small against the correction coefficients of both clocks, so the two
  correction factors of the retained ratio stay within `1/4` of one on twice the slot polydisc. -/
  slot_small : slot * (1 + ∑ s : FastSlotIndex g,
    (‖fastThetaCoeff g 1 s.1‖ + ‖fastThetaCoeff g 0 s.1‖)) ≤ 1 / 8
  /-- The amplitude radius of the rooms. -/
  amplitude : ℝ
  amplitude_pos : 0 < amplitude
  amplitude_le : 4 * amplitude ≤ Φ.amplitude
  /-- The state radius of the rooms. -/
  state : ℝ
  state_pos : 0 < state
  state_le : 2 * state ≤ Φ.stateRadius
  /-- The parameter radius of the rooms. -/
  parameter : ℝ
  parameter_pos : 0 < parameter
  parameter_le : 2 * parameter ≤ Φ.parameterRadius
  /-- The coefficient points of the box lie well inside the room radii. -/
  amplitude_cover : ∀ w ∈ box, ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) w)‖ < amplitude
  state_cover : ∀ w ∈ box, ‖(fastCoefficientPoint (fastChartData A) w).2.2.1‖ < state
  parameter_cover : ∀ w ∈ box,
    ‖(fastCoefficientPoint (fastChartData A) w).2.2.2 - complexify S.parameterCenter‖ < parameter
  /-- The amplitude radius lies in the amplitude room of the continued passage, where Picard iteration on the
  integration paths is a contraction in a fixed state box. Source: `08-mixed.tex:261–305`. -/
  amplitude_passage : amplitude ≤ mixedFastPassageAmplitude (mixedRoomData S)
  /-- The coefficient points of the doubled chart ball lie well inside the room radii.
  Source: `08-mixed.tex:261–305,1138–1155`. -/
  ball_cover : ∀ w ∈ Metric.ball (fun j => (b j : ℂ)) (2 * radius),
    ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) w)‖ < amplitude ∧
      ‖(fastCoefficientPoint (fastChartData A) w).2.2.1‖ < state ∧
      ‖(fastCoefficientPoint (fastChartData A) w).2.2.2 - complexify S.parameterCenter‖ < parameter
  /-- The final-bin constant. -/
  finalConstant : ℝ
  finalConstant_pos : 0 < finalConstant
  /-- From the first band without bins on, a multi-index matching a label has inverse-ratio degree below the
  final-bin constant times the size of the label's entries before that band (the triangular solve over the
  lexicographically positive slot exponents), so the truncations of all bins from the label's final bin on keep
  every matched inverse-ratio degree. Source: `08-mixed.tex:1170–1183,1366–1408`. -/
  final_dominates : ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j ≤ m) (α : Space j)
    (β : Fin (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).count → ℕ),
    g.retirementNode.val + 1 ≤ j →
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Matches j hj α β →
    (β (fastPoleRatio g (fastExtension D)).inverseSlot : ℝ) + 1 ≤
      finalConstant * (1 + ∑ l : Fin j, if l.val < g.retirementNode.val + 1 then |α l| else 0)
  /-- A Gevrey-1 rate of the endpoint inverse-slope coefficients, independent of the charge and of the
  balanced degree, with majorants summable against twice the amplitude radius and any balanced radius,
  on twice the state and parameter radii (`fastEndpoint_gevrey` at radii inside the damped size).
  Source: `08-mixed.tex:1073–1137`. -/
  gevreyRate : ℝ
  gevreyRate_pos : 0 < gevreyRate
  endpoint_gevrey : ∀ (degree : ℕ) (R : ℝ), 1 ≤ R →
    ∃ maj : (MixedFastIndex S × MixedFastIndex S) → ℕ → ℝ,
      (∀ μ ell, 0 ≤ maj μ ell) ∧
      Summable (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
        maj z.1 z.2 * (2 * amplitude) ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) * R ^ z.2) ∧
      ∀ (ell q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S) (v : ℂ)
        (η : ComplexSpace S.ordinaryDimension), ‖v‖ < 2 * state →
        ‖η - complexify S.parameterCenter‖ < 2 * parameter →
        ‖fastEndpointInfinityCoefficient S degree ell q μ (v, η)‖ ≤
          gevreyRate ^ q * (q.factorial : ℝ) * maj μ ell
  /-- The endpoint inverse-slope coefficients are holomorphic on twice the state and parameter radii
  (`fastEndpoint_gevrey` at radii inside the damped size). Source: `08-mixed.tex:1009–1022,1073–1137`. -/
  endpoint_analytic : ∀ (degree ell q : ℕ) (μ : MixedFastIndex S × MixedFastIndex S),
    AnalyticOnNhd ℂ (fastEndpointInfinityCoefficient S degree ell q μ)
      {v : FastEndpointOrdinaryPoint S | ‖v.1‖ < 2 * state ∧ ‖v.2 - complexify S.parameterCenter‖ < 2 * parameter}
  /-- The disk radius of the endpoint factors of each charge degree in the inverse slope. -/
  diskRadius : ℕ → ℝ
  diskRadius_pos : ∀ degree, 0 < diskRadius degree
  /-- The endpoint factors of a charge degree, read in the inverse slope `h`, extend analytically across `h = 0` on
  the disks `|h| < diskRadius degree / (M₀ + 1)` of their total endpoint degree `M₀`, uniformly on twice the
  amplitude, state and parameter radii, with majorants summable jointly over the endpoint pair and the balanced
  degree against any balanced radius `R ≥ 1` (`fastEndpointFactor_disk` at radii inside the damped size). For a
  fixed main charge an individual tree is analytic for `|h| < ε_A / (1 + M₀)`, with `ε_A` depending on the charge
  only. Source: `08-mixed.tex:527–542,738–746,1073–1080`. -/
  endpoint_disk : ∀ (degree : ℕ) (R : ℝ), 1 ≤ R →
    ∃ A : (MixedFastIndex S × MixedFastIndex S) → ℕ → ℝ,
      (∀ ell, InverseSlopeDisk S (fun μ : MixedFastIndex S × MixedFastIndex S =>
          additiveFastDegree μ.1 + additiveFastDegree μ.2) (diskRadius degree)
        (2 * amplitude) (2 * state) (2 * parameter) (fun μ => A μ ell)
        (fun μ c y => fastEndpointFactor S degree ell μ.1 μ.2 y.2 y.1 c)) ∧
      Summable (fun z : (MixedFastIndex S × MixedFastIndex S) × ℕ =>
        A z.1 z.2 * (3 / 2 * (2 * amplitude)) ^ (additiveFastDegree z.1.1 + additiveFastDegree z.1.2) *
          R ^ z.2)
  /-- The truncation fraction is small against the Gevrey rate and the charge-cutoff fraction, so the
  truncated inverse-ratio sums of every bin are dominated by a geometric series of ratio `1/2`.
  Source: `08-mixed.tex:1166–1183`. -/
  gevrey_small : gevrey * gevreyRate ≤ 64 * cutoff
  /-- The constants belong to a fast-damping substitution: every layer charge has a positive intercept, so every
  nonzero balanced index has left and right charge at least the charge step and carries a positive power of the
  damping argument. Source: `08-mixed.tex:1009–1017`. -/
  damped : S.damped = true

end Hilbert16.MixedLayers
