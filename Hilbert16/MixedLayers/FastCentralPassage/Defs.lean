import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedKernelPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Room
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.OneRateLayers.ChartRestriction
/-!
# The continued fast-damping passage and the central function

For `c = W/L → ∞` the damped passage `z' = -W z + L g(E(t), H(t), z, η)` continues holomorphically
to complex clocks: along the straight segment when `cos arg L` has a fixed positive lower bound, and
along the polygon `0, S, L - S, L` in the fast time `θ = L t` otherwise, where `S` is a fixed multiple
of `log |L|` and `|L| cos arg W ≫ S` keeps the damping monotone. The two clock regions below encode these
two path conditions; on each, the stable propagator has bounded modulus, the layer profiles have
integrated size a fixed multiple of their amplitudes, and Picard iteration contracts in a fixed state
disk. The central function of the fast-damping pre-chart is the jet of this passage at the complex
passage point.
Source: `08-mixed.tex:3–65,209–305,1138–1225`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- Clocks for the straight path: `Re L > T`, `|L| < (2 + δ) Re L` (so `cos arg L > 1/(2 + δ)`) and `Re W > T`.
Source: `08-mixed.tex:282–284`. -/
def mixedFastStraightClocks (T δ : ℝ) : Set (ℂ × ℂ) :=
  {p | T < p.1.re ∧ ‖p.1‖ < (2 + δ) * p.1.re ∧ T < p.2.re}

/-- Clocks for the polygon path: `Re L, Re W > T`, `Re L > K (log |L| + 1)` (the polygon offset fits),
`Re (W conj L) > -δ (|L| + |W|)` (the homogeneous action `c` has nearly nonnegative real part), and
`K (log |L| + 1) |W| < |L| Re W + δ (|L| + |W|)` (that is, `|L| cos arg W ≫ log |L|`: monotone damping
on the middle side). Source: `08-mixed.tex:261–290`. -/
def mixedFastPolygonClocks (T K δ : ℝ) : Set (ℂ × ℂ) :=
  {p | T < p.1.re ∧ T < p.2.re ∧ K * (Real.log ‖p.1‖ + 1) < p.1.re ∧
    -δ * (‖p.1‖ + ‖p.2‖) < (p.2 * (starRingEnd ℂ) p.1).re ∧
    K * (Real.log ‖p.1‖ + 1) * ‖p.2‖ < ‖p.1‖ * p.2.re + δ * (‖p.1‖ + ‖p.2‖)}

/-- The clocks of the continued fast-damping passage. Source: `08-mixed.tex:282–297`. -/
def mixedFastClocks (T K δ : ℝ) : Set (ℂ × ℂ) :=
  mixedFastStraightClocks T δ ∪ mixedFastPolygonClocks T K δ

/-- The inner coefficient box of the continued passage. -/
def mixedFastInnerBox (S : MixedSpec) : Set (MixedCoefficientPoint S) :=
  mixedCoefficientBox S (mixedFastPassageAmplitude (mixedRoomData S)) (S.stateRadius / 8) (S.parameterRadius / 4)

/-- The outer coefficient box of the continued passage. -/
def mixedFastOuterBox (S : MixedSpec) : Set (MixedCoefficientPoint S) :=
  mixedCoefficientBox S (2 * mixedFastPassageAmplitude (mixedRoomData S)) (S.stateRadius / 4)
    (S.parameterRadius / 2)

/-- Layer profiles at complex clocks and complex time: `e_j exp (-(α_j + β_j W/L) L t)`. -/
def mixedComplexProfiles (R : MixedRateList) (L W t : ℂ) (e : ComplexSpace R.count) : ComplexSpace R.count :=
  fun j => e j * Complex.exp (-((R.intercept j : ℂ) + (R.slope j : ℂ) * (W / L)) * L * t)

/-- The damped mixed field at complex clocks, real time `t`, state `z` and coefficient point `x`:
`-W z + L g(E(t), H(1 - t), z, η)`. Source: `08-mixed.tex:8–39`. -/
def mixedFastField (S : MixedSpec) (L W : ℂ) (t : ℝ) (z : ℂ) (x : MixedCoefficientPoint S) : ℂ :=
  -W * z + L * S.field.value (Fin.append (Fin.append (Fin.append
    (mixedComplexProfiles S.left L W (t : ℂ) x.1) (mixedComplexProfiles S.right L W (1 - (t : ℂ)) x.2.1))
      (fun _ : Fin 1 => z)) x.2.2.2)

/-- The continued fast-damping passage: holomorphic and bounded on the outer clocks and the outer
coefficient box, equal to the actual transfer at admitted real arguments, and on straight clocks the
endpoint of a solution of the damped equation along real time that stays in half the state disk.
Source: `08-mixed.tex:261–305` (`lem:mixed-actual`). -/
structure MixedFastPassage (S : MixedSpec) where
  output : ℂ × ℂ → MixedCoefficientPoint S → ℂ
  threshold : ℝ
  offset : ℝ
  offset_large : 1 ≤ offset
  threshold_large : 64 * offset + 68 ≤ threshold
  analytic : AnalyticOnNhd ℂ (Function.uncurry output)
    (mixedFastClocks (threshold / 2) (offset / 2) 17 ×ˢ mixedFastOuterBox S)
  outputBound : ℝ
  output_bounded : ∀ p ∈ mixedFastClocks (threshold / 2) (offset / 2) 17, ∀ x ∈ mixedFastOuterBox S,
    ‖output p x‖ ≤ outputBound
  real_identity : ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S), ∀ x ∈ K.domain,
    let (L, W, _, _, _, _) := C.layout x
    ((L : ℂ), (W : ℂ)) ∈ mixedFastClocks (threshold / 2) (offset / 2) 17 →
      mixedKernelPoint C x ∈ mixedFastOuterBox S →
        (K.transfer x : ℂ) = output ((L : ℂ), (W : ℂ)) (mixedKernelPoint C x)
  straight_solution : ∀ p ∈ mixedFastStraightClocks (threshold / 2) 17, ∀ x ∈ mixedFastOuterBox S,
    ∃ z : ℝ → ℂ, z 0 = x.2.2.1 ∧ z 1 = output p x ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ‖z t‖ < S.stateRadius / 2 ∧
        HasDerivWithinAt z (mixedFastField S p.1 p.2 t (z t) x) (Icc 0 1) t

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}

-- `mixedOutputJet` (the complex jet along a word in the layout directions) lives in
-- `Weighted/FastPresentationValues.lean`, where the word jets of the presentation values use it.

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {C : MixedCertificate K S}

/-- The central domain: ordinary part in the inner chart ball and complex clocks in the inner clocks of
the passage. Source: `08-mixed.tex:209–305,1138–1155`. -/
def fastCentralDomain (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
    Set (ComplexSpace (n + k)) :=
  {x | complexOrdinaryPart x ∈ Metric.ball (fun j => (b j : ℂ)) κ.radius ∧
    ((fastChartData A).point x).1 ∈ mixedFastClocks P.threshold P.offset 1}

/-- The central value: the jet of the continued passage at the complex passage point.
Source: `08-mixed.tex:209–305,1140–1151`. -/
def fastCentralValue (P : MixedFastPassage S) (A : PrimitiveFlagMap (.mixed S C) D) (word : List (Fin a)) :
    ComplexSpace (n + k) → ℂ :=
  fun x => mixedOutputJet C (Function.uncurry P.output) word ((fastChartData A).point x)

/-- The free inputs at which every real point of the restricted chart ball lies in the central domain
(an open set). -/
def fastFreeDomain (P : MixedFastPassage S) {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) :
    Set (Space k) :=
  interior {s | s ∈ D.freeDomain ∧ ∀ t ∈ Metric.ball b ((fastExtension D).restrict κ.radius κ.radius_pos).radius,
    complexify (Fin.append t s) ∈ fastCentralDomain P κ}

end Hilbert16.MixedLayers
