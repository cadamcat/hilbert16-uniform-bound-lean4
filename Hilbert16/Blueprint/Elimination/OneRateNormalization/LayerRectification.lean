import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems

/-!
# `LayerRectification`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Complex extension of the actual regular base flow and the resulting
rectified field. Its value is the original field divided by the actual
state derivative of that flow. Source: `07-regular.tex:68–81`. -/
structure LayerRectification (S : LayerSpec) where
  timeRadius : ℝ
  time_positive : 0 < timeRadius
  time_inside : 16 * timeRadius < S.base.stateSlack
  stateRadius : ℝ
  state_positive : 0 < stateRadius
  state_inside : 16 * stateRadius < S.base.stateRadius
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_inside : 16 * parameterRadius < S.base.parameterRadius
  fastRadius : ℝ
  fast_positive : 0 < fastRadius
  fast_inside : 16 * fastRadius < S.profileRadius
  flow : OneRatePoint S.ordinaryDimension → ℂ
  flow_analytic : AnalyticOnNhd ℂ flow (oneRateBox S.base.stateCenter
    S.base.parameterCenter timeRadius stateRadius parameterRadius)
  flow_real : ∀ (s z : ℝ) (η : Space S.ordinaryDimension),
    ((s : ℂ), (z : ℂ), complexify η) ∈ oneRateBox S.base.stateCenter
      S.base.parameterCenter timeRadius stateRadius parameterRadius →
    flow ((s : ℂ), (z : ℂ), complexify η) = (S.base.flow (η, s, z) : ℂ)
  flow_initial : ∀ z η, (0, z, η) ∈ oneRateBox S.base.stateCenter
    S.base.parameterCenter timeRadius stateRadius parameterRadius → flow (0, z, η) = z
  flow_regular : ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
    timeRadius stateRadius parameterRadius,
    deriv (fun z => flow (x.1, z, x.2.2)) x.2.1 ≠ 0
  field : OneRatePoint S.ordinaryDimension × ComplexSpace (layerFastDimension S) → ℂ
  field_analytic : AnalyticOnNhd ℂ field {y | y.1 ∈ oneRateBox S.base.stateCenter
    S.base.parameterCenter timeRadius stateRadius parameterRadius ∧ ‖y.2‖ < fastRadius}
  bound : ℝ
  bound_positive : 0 < bound
  bounded : ∀ (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S)),
    x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
    timeRadius stateRadius parameterRadius → ‖E‖ < fastRadius → ‖field (x, E)‖ ≤ bound
  field_room : ∀ (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S)),
    x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
    timeRadius stateRadius parameterRadius → ‖E‖ < fastRadius →
    Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => x.1)
      (fun i => E (Fin.castAdd S.right.count i)))
        (fun i => E (Fin.natAdd S.left.count i))) (fun _ : Fin 1 => flow x))
          x.2.2 ∈ S.field.domain
  field_identity : ∀ (x : OneRatePoint S.ordinaryDimension) (E : ComplexSpace (layerFastDimension S)),
    x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
    timeRadius stateRadius parameterRadius → ‖E‖ < fastRadius →
    field (x, E) = (deriv (fun z => flow (x.1, z, x.2.2)) x.2.1)⁻¹ *
      S.field.value (Fin.append (Fin.append (Fin.append (Fin.append
        (fun _ : Fin 1 => x.1) (fun i => E (Fin.castAdd S.right.count i)))
          (fun i => E (Fin.natAdd S.left.count i))) (fun _ : Fin 1 => flow x)) x.2.2)
  zero_fast : ∀ x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
    timeRadius stateRadius parameterRadius, field (x, 0) = 0
