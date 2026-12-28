import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Complexified layer passages: arguments, sectors and polygons

The bounded arguments of a layer passage are complexified on boxes about the
base state and parameter centers; the clock is complexified on a logarithmic
sector. The passage is continued along the polygon `0, S, q - S, q` in the
fast time `D = q s`, with `S = log q`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The complex box of the rectified field. -/
abbrev rectBox {S : LayerSpec} (R : LayerRectification S) : Set (OneRatePoint S.ordinaryDimension) :=
  oneRateBox S.base.stateCenter S.base.parameterCenter R.timeRadius R.stateRadius R.parameterRadius

/-- Complexified bounded layer arguments: left and right amplitudes, input
state and ordinary field parameters. -/
abbrev LayerBoundedPoint (S : LayerSpec) :=
  ComplexSpace S.left.count × ComplexSpace S.right.count × ℂ × ComplexSpace S.ordinaryDimension

/-- The complex box of bounded layer arguments with the given amplitude,
input and parameter radii about the base state and parameter centers. -/
def layerBoundedBox (S : LayerSpec) (amplitude inputRadius parameterRadius : ℝ) :
    Set (LayerBoundedPoint S) :=
  {w | ‖w.1‖ < amplitude ∧ ‖w.2.1‖ < amplitude ∧
    ‖w.2.2.1 - (S.base.stateCenter : ℂ)‖ < inputRadius ∧
    ‖w.2.2.2 - complexify S.base.parameterCenter‖ < parameterRadius}

/-- Complex clocks whose real part is large and dominates a fixed multiple of
the logarithm of their modulus. Source: `07-regular.tex:83–90`. -/
def clockSector (threshold slope : ℝ) : Set ℂ :=
  {q | threshold < q.re ∧ slope * Real.log ‖q‖ < q.re}

/-- The complexified bounded arguments of a real kernel argument. -/
def layerBoundedArguments {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (x : Space a) : LayerBoundedPoint S :=
  let (_, e, d, z, η) := C.layout x
  (complexify e, complexify d, (z : ℂ), complexify η)

/-- The real clock of a kernel argument. -/
def layerClock {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) (x : Space a) : ℝ :=
  (C.layout x).1

/-- The logarithmic offset `S = log q` of the layer polygon. -/
def polygonOffset (q : ℂ) : ℂ := Complex.log q

/-- Starting points of the three segments of the polygon `0, S, q - S, q`. -/
def polygonStart (q : ℂ) : Fin 3 → ℂ := ![0, polygonOffset q, q - polygonOffset q]

/-- Velocities of the three segments of the polygon `0, S, q - S, q`. -/
def polygonVelocity (q : ℂ) : Fin 3 → ℂ :=
  ![polygonOffset q, q - 2 * polygonOffset q, polygonOffset q]

/-- The point with parameter `σ ∈ [0, 1]` on segment `j` of the polygon. -/
def polygonPoint (q : ℂ) (j : Fin 3) (σ : ℝ) : ℂ := polygonStart q j + (σ : ℂ) * polygonVelocity q j

/-- The endpoint layers at fast time `D`: left amplitudes times `exp (-a D)`
and right amplitudes times `exp (-b (q - D))`. -/
def layerFastProfile (S : LayerSpec) (q D : ℂ) (w : LayerBoundedPoint S) :
    ComplexSpace (layerFastDimension S) :=
  Fin.append (fun i => w.1 i * Complex.exp (-(S.left.weight i : ℂ) * D))
    (fun i => w.2.1 i * Complex.exp (-(S.right.weight i : ℂ) * (q - D)))

/-- The rectified layer field along segment `j` of the polygon, as a field in
the segment parameter: `y_σ = D'(σ) W̃ (D / q, y, η; E, H)`. -/
def layerPolygonField {S : LayerSpec} (R : LayerRectification S) (j : Fin 3)
    (p : ℂ × LayerBoundedPoint S) (σ : ℝ) (y : ℂ) : ℂ :=
  polygonVelocity p.1 j * R.field ((polygonPoint p.1 j σ / p.1, y, p.2.2.2.2),
    layerFastProfile S p.1 (polygonPoint p.1 j σ) p.2)

/-- The point at which the original base field is evaluated. -/
def basePoint {n : ℕ} (t z : ℂ) (η : ComplexSpace n) : ComplexSpace (1 + 1 + n) :=
  Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η

/-- The point at which the original layer field is evaluated. -/
def layerPoint (S : LayerSpec) (t : ℂ) (E : ComplexSpace S.left.count)
    (H : ComplexSpace S.right.count) (z : ℂ) (η : ComplexSpace S.ordinaryDimension) :
    ComplexSpace (1 + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
  Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
    (fun _ : Fin 1 => z)) η

/-- The original field of a real layer passage with clock `q` and bounded
arguments `(e, d, η)`, at slow time `t` and state `z`. -/
def layerRealField (S : LayerSpec) (q : ℝ) (e : Space S.left.count) (d : Space S.right.count)
    (η : Space S.ordinaryDimension) (t z : ℝ) : ℝ :=
  S.base.field.realValue (Fin.append (Fin.append (fun _ : Fin 1 => t) (fun _ : Fin 1 => z)) η) +
    q * S.field.realValue (Fin.append (Fin.append (Fin.append
      (Fin.append (fun _ : Fin 1 => t) (layerProfiles S.left q t e))
        (layerProfiles S.right q (1 - t) d)) (fun _ : Fin 1 => z)) η)

/-- Real slow times and states at which both original fields are defined. -/
def layerRealFieldDomain (S : LayerSpec) (q : ℝ) (e : Space S.left.count)
    (d : Space S.right.count) (η : Space S.ordinaryDimension) : Set (ℝ × ℝ) :=
  {x | basePoint (x.1 : ℂ) (x.2 : ℂ) (complexify η) ∈ S.base.field.domain ∧
    layerPoint S (x.1 : ℂ) (complexify (layerProfiles S.left q x.1 e))
      (complexify (layerProfiles S.right q (1 - x.1) d)) (x.2 : ℂ) (complexify η) ∈ S.field.domain}

/-- The amplitude room of the finite charge description: the actual state
stays inside the state room of the normalization, and the pure one-side
transformations are small there. -/
def layerChargeAmplitude {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) : ℝ :=
  min (N.stateRadius * R.fastRadius / (256 * R.bound))
    (N.stateRadius * N.fastRadius /
      (256 * (1 + N.constant true (.left 0) + N.constant true (.right 0))))

theorem layerChargeAmplitude_pos {S : LayerSpec} {R : LayerRectification S}
    (N : LayerFormalNormalization R) : 0 < layerChargeAmplitude N := by
  have h1 := N.constant_positive true (.left 0)
  have h2 := N.constant_positive true (.right 0)
  exact lt_min (div_pos (mul_pos N.state_positive R.fast_positive)
    (mul_pos (by norm_num) R.bound_positive))
    (div_pos (mul_pos N.state_positive N.fast_positive) (by positivity))

/-- The actual layer passage continued holomorphically in the clock on a
logarithmic sector and in the bounded arguments on the doubled library box.
It is the same function for every compatible certificate and agrees with the
real transfer of every compatible kernel. It is the endpoint base-flow
operation applied to the solution of the rectified integral equation along the
three segments of the polygon `0, S, q - S, q`. Source: `07-regular.tex:62–136`. -/
structure LayerComplexPassage {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} (B : LayerLibrarySize N) where
  output : ℂ → LayerBoundedPoint S → ℂ
  sectorThreshold : ℝ
  sectorSlope : ℝ
  sectorSlope_positive : 0 < sectorSlope
  analytic : AnalyticOnNhd ℂ (Function.uncurry output)
    (clockSector sectorThreshold sectorSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius))
  real_identity : ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S), B.Compatible C →
    ∀ x ∈ K.domain, (K.transfer x : ℂ) = output (layerClock C x : ℂ) (layerBoundedArguments C x)
  real_sector : ∀ q : ℝ, B.threshold < q → (q : ℂ) ∈ clockSector sectorThreshold sectorSlope
  amplitude_small : B.amplitude ≤ layerChargeAmplitude N
  segment : Fin 3 → ℂ × LayerBoundedPoint S → ℝ → ℂ
  segment_continuous : ∀ j, ContinuousOn (fun x : (ℂ × LayerBoundedPoint S) × ℝ => segment j x.1 x.2)
    ((clockSector sectorThreshold sectorSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius)) ×ˢ Icc 0 1)
  segment_start : ∀ p ∈ clockSector sectorThreshold sectorSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
    segment 0 p 0 = p.2.2.2.1 ∧ segment 1 p 0 = segment 0 p 1 ∧ segment 2 p 0 = segment 1 p 1
  segment_equation : ∀ j, ∀ p ∈ clockSector sectorThreshold sectorSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
    ∀ τ ∈ Icc (0 : ℝ) 1, segment j p τ = segment j p 0 +
      ∫ σ in (0 : ℝ)..τ, layerPolygonField R j p σ (segment j p σ)
  segment_states : ∀ j, ∀ p ∈ clockSector sectorThreshold sectorSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
    ∀ τ ∈ Icc (0 : ℝ) 1, ‖segment j p τ - (S.base.stateCenter : ℂ)‖ < R.stateRadius / 4
  output_eq : ∀ q w, output q w = R.flow ((1 : ℂ), segment 2 (q, w) 1, w.2.2.2)
  /-- A wider sector, on which the passage is still holomorphic and bounded:
  the passage sector lies inside it with a unit margin, so Cauchy estimates
  in the clock hold at every clock of the passage sector. -/
  outerThreshold : ℝ
  outerSlope : ℝ
  outerThreshold_nonneg : 0 ≤ outerThreshold
  outer_analytic : AnalyticOnNhd ℂ (Function.uncurry output)
    (clockSector outerThreshold outerSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius))
  sector_margin : ∀ q ∈ clockSector sectorThreshold sectorSlope,
    Metric.ball q 1 ⊆ clockSector outerThreshold outerSlope
  outputBound : ℝ
  output_bounded : ∀ p ∈ clockSector outerThreshold outerSlope ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
    ‖Function.uncurry output p‖ ≤ outputBound

end Hilbert16.OneRateLayers
