import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# Reduced systems of a layer passage

Modulo the ideal of fast monomials whose left and right charges both exceed the
budget `K`, the canonical normalization consists of finitely many fixed-side
tails. Truncated at slow order `J`, it conjugates the passage to a drift by the
balanced monomials, all of positive charge. With the layer exponential `ζ`,
the clock-weighted layer exponential `Q` and the inverse clock `h` as
independent small variables, the reduced system is: the inverse of the input
transform at slow time zero with right layers `d ζ ^ b`, the balanced drift
`Q ζ ^ (k - 1)` at charge `k` on the slow interval, and the output transform at
slow time one with left layers `e ζ ^ a`, followed by the endpoint base-flow
operation.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Fast multi-indices retained modulo the ideal of monomials whose left and
right charges both exceed `K`. -/
def chargeRetained (S : LayerSpec) (K : ℕ) (μ : LayerFastIndex S) : Prop :=
  layerLeftCharge S μ ≤ K ∨ layerRightCharge S μ ≤ K

instance (S : LayerSpec) (K : ℕ) (μ : LayerFastIndex S) : Decidable (chargeRetained S K μ) := by
  unfold chargeRetained; infer_instance

/-- The canonical transform modulo the charge ideal, truncated at slow order
`J`, at the slow point `x`, fast arguments `E` and inverse clock `h`. -/
def chargeTransform {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    (K J : ℕ) (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S))
    (h : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
    if chargeRetained S K μ then N.transform j μ x * fastMonomial E μ else 0

/-- The canonical balanced drift modulo the charge ideal, truncated at slow
order `J`, with the charge `k` of a balanced monomial carried by `ζ ^ (k - 1)`
and its amplitude factor by the bounded layer amplitudes. -/
def chargeDrift {S : LayerSpec} {R : LayerRectification S} (N : LayerFormalNormalization R)
    (K J : ℕ) (w : LayerBoundedPoint S) (x : OneRatePoint S.ordinaryDimension) (ζ h : ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, h ^ j * ∑' μ : LayerFastIndex S,
    if chargeRetained S K μ ∧ 1 ≤ layerLeftCharge S μ then
      N.drift j μ x * fastMonomial (Fin.append w.1 w.2.1) μ * ζ ^ (layerLeftCharge S μ - 1)
    else 0

/-- Fast arguments at slow time zero: left amplitudes and right amplitudes
times `ζ ^ b`. -/
def layerEndpointRight (S : LayerSpec) (w : LayerBoundedPoint S) (ζ : ℂ) :
    ComplexSpace (layerFastDimension S) :=
  Fin.append w.1 (fun i => w.2.1 i * ζ ^ S.right.weight i)

/-- Fast arguments at slow time one: left amplitudes times `ζ ^ a` and right
amplitudes. -/
def layerEndpointLeft (S : LayerSpec) (w : LayerBoundedPoint S) (ζ : ℂ) :
    ComplexSpace (layerFastDimension S) :=
  Fin.append (fun i => w.1 i * ζ ^ S.left.weight i) w.2.1

/-- A reduced system of the passage for every charge budget and slow order:
the inverse of the input transform and the solution of the balanced drift on
the slow interval, holomorphic in `(ζ, Q, h)` on the reduced polydisc and in
the bounded arguments on the doubled box, inside the normalization room. Its
endpoint output changes by the order of the first omitted inverse-clock power
when the slow order is raised, and by the next charge when the charge budget
is raised.
Source: `07-regular.tex:334–397`. -/
structure LayerReducedSystem {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} (Φ : LayerComplexPassage B) where
  radius : ℕ → ℝ
  radius_positive : ∀ K, 0 < radius K
  radius_le_one : ∀ K, radius K ≤ 1
  dummy : ℕ → ℝ
  dummy_positive : ∀ K, 0 < dummy K
  input : ℕ → ℕ → ℂ × ℂ × ℂ → LayerBoundedPoint S → ℂ
  path : ℕ → ℕ → ℂ × ℂ × ℂ → LayerBoundedPoint S → ℝ → ℂ
  input_analytic : ∀ K J, AnalyticOnNhd ℂ (fun x : (ℂ × ℂ × ℂ) × LayerBoundedPoint S =>
      input K J x.1 x.2)
    (reducedPolydisc (radius K) (dummy K) J ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius))
  path_analytic : ∀ K J, ∀ s ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ
    (fun x : (ℂ × ℂ × ℂ) × LayerBoundedPoint S => path K J x.1 x.2 s)
    (reducedPolydisc (radius K) (dummy K) J ×ˢ
      layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius))
  path_continuous : ∀ K J p w, p ∈ reducedPolydisc (radius K) (dummy K) J →
    w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
    ContinuousOn (path K J p w) (Icc 0 1)
  input_equation : ∀ K J p w, p ∈ reducedPolydisc (radius K) (dummy K) J →
    w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
    w.2.2.1 = input K J p w + chargeTransform N K J ((0 : ℂ), input K J p w, w.2.2.2)
      (layerEndpointRight S w p.1) p.2.2
  path_equation : ∀ K J p w, p ∈ reducedPolydisc (radius K) (dummy K) J →
    w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
    ∀ s ∈ Icc (0 : ℝ) 1, path K J p w s = input K J p w +
      ∫ σ in (0 : ℝ)..s, p.2.1 * chargeDrift N K J w ((σ : ℂ), path K J p w σ, w.2.2.2) p.1 p.2.2
  path_states : ∀ K J p w, p ∈ reducedPolydisc (radius K) (dummy K) J →
    w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
    ∀ s ∈ Icc (0 : ℝ) 1, ‖path K J p w s - (S.base.stateCenter : ℂ)‖ ≤ N.stateRadius
  output_states : ∀ K J p w, p ∈ reducedPolydisc (radius K) (dummy K) J →
    w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius) →
    ‖path K J p w 1 + chargeTransform N K J ((1 : ℂ), path K J p w 1, w.2.2.2)
      (layerEndpointLeft S w p.1) p.2.2 - (S.base.stateCenter : ℂ)‖ ≤ R.stateRadius / 2
  value_order_consistent : ∀ K J J', J ≤ J' →
    ∀ w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
    ∃ C : ℝ, ∀ x ∈ reducedPolydisc (radius K) (dummy K) J',
      ‖R.flow ((1 : ℂ), path K J x w 1 + chargeTransform N K J ((1 : ℂ), path K J x w 1, w.2.2.2)
          (layerEndpointLeft S w x.1) x.2.2, w.2.2.2) -
        R.flow ((1 : ℂ), path K J' x w 1 + chargeTransform N K J' ((1 : ℂ), path K J' x w 1,
          w.2.2.2) (layerEndpointLeft S w x.1) x.2.2, w.2.2.2)‖ ≤ C * ‖x.2.2‖ ^ J
  value_charge_consistent : ∀ K K' J, K ≤ K' →
    ∀ w ∈ layerBoundedBox S (2 * B.amplitude) (2 * B.inputRadius) (2 * B.parameterRadius),
    ∃ C ε : ℝ, 0 < ε ∧ ∀ x : ℂ × ℂ × ℂ, ‖x.1‖ < ε → ‖x.2.1‖ < ε → ‖x.2.2‖ < ε →
      ‖R.flow ((1 : ℂ), path K J x w 1 + chargeTransform N K J ((1 : ℂ), path K J x w 1, w.2.2.2)
          (layerEndpointLeft S w x.1) x.2.2, w.2.2.2) -
        R.flow ((1 : ℂ), path K' J x w 1 + chargeTransform N K' J ((1 : ℂ), path K' J x w 1,
          w.2.2.2) (layerEndpointLeft S w x.1) x.2.2, w.2.2.2)‖ ≤
        C * (max ‖x.1‖ ‖x.2.1‖) ^ (K + 1)

variable {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}

/-- The reduced endpoint output: output transform at slow time one followed by
the endpoint base-flow operation. -/
def LayerReducedSystem.value (Y : LayerReducedSystem Φ) (K J : ℕ) (p : ℂ × ℂ × ℂ)
    (w : LayerBoundedPoint S) : ℂ :=
  R.flow ((1 : ℂ), Y.path K J p w 1 + chargeTransform N K J ((1 : ℂ), Y.path K J p w 1, w.2.2.2)
    (layerEndpointLeft S w p.1) p.2.2, w.2.2.2)

end Hilbert16.OneRateLayers
