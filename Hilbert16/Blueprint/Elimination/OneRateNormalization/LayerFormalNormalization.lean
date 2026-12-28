import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels

/-!
# `LayerFormalNormalization`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateNormalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set
open scoped BigOperators Topology

/-- Canonical slow-strip layer coefficients. Separate row and column
majorants retain each entire opposite tail on the SAME positive fast disk.
The radii precede every side index, slow order and derivative request.
Source: `07-regular.tex:184–303`. -/
structure LayerFormalNormalization {S : LayerSpec} (R : LayerRectification S) where
  timeRadius : ℝ
  time_positive : 0 < timeRadius
  time_inside : 8 * timeRadius < R.timeRadius
  stateRadius : ℝ
  state_positive : 0 < stateRadius
  state_inside : 8 * stateRadius < R.stateRadius
  parameterRadius : ℝ
  parameter_positive : 0 < parameterRadius
  parameter_inside : 8 * parameterRadius < R.parameterRadius
  fastRadius : ℝ
  fast_positive : 0 < fastRadius
  fast_inside : 8 * fastRadius < R.fastRadius
  transform : LayerFormalArray S
  drift : LayerFormalArray S
  equations : LayerFormalEquations R (oneRateBox S.base.stateCenter
    S.base.parameterCenter (4 * timeRadius) (4 * stateRadius) (4 * parameterRadius)) transform drift
  analytic : ∀ (kind : Bool) j μ, AnalyticOnNhd ℂ (if kind then transform j μ else drift j μ)
    (oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * timeRadius) (4 * stateRadius) (4 * parameterRadius))
  unique : ∀ t C, LayerFormalEquations R (oneRateBox S.base.stateCenter
    S.base.parameterCenter (4 * timeRadius) (4 * stateRadius) (4 * parameterRadius)) t C →
    ∀ j μ x, x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * timeRadius) (4 * stateRadius) (4 * parameterRadius) →
      t j μ x = transform j μ x ∧ C j μ x = drift j μ x
  constant : Bool → LayerTailRequest S → ℝ
  constant_positive : ∀ kind r, 0 < constant kind r
  majorant : Bool → (r : LayerTailRequest S) → ℕ → (Fin r.dimension → ℕ) → ℝ
  majorant_nonnegative : ∀ kind r j ν, 0 ≤ majorant kind r j ν
  majorizes : ∀ kind r j ν x, x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
    (4 * timeRadius) (4 * stateRadius) (4 * parameterRadius) →
    ‖(if kind then transform j (r.index ν) x else drift j (r.index ν) x)‖ ≤ majorant kind r j ν
  summable : ∀ kind r j, Summable (fun ν => majorant kind r j ν *
    fastRadius ^ additiveFastDegree ν)
  gevrey : ∀ kind r j, (∑' ν, majorant kind r j ν * fastRadius ^ additiveFastDegree ν) ≤
    constant kind r ^ (j + 1) * (j.factorial : ℝ)
