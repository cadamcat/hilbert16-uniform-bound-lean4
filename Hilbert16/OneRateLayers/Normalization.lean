import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Dimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.Index
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastIndex
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalArray
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalEquations
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerTailRequest
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateBox
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateLayerNormalizationStatement
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRatePoint
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FormalBasics
import Hilbert16.OneRateLayers.FormalSolution
import Hilbert16.OneRateLayers.Pending.LayerSolutionBound
import Hilbert16.OneRateLayers.Pending.OneRateBoxOpen
/-!
# Canonical one-rate layer formal normalizations

The balanced projection and charge-imbalance equations are triangular in the
total fast degree and then in the slow order. They determine the transform
and the balanced drift uniquely on every open part of a fixed room. Separate
fixed-side tail majorants on one common fast disk give the Gevrey bounds.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

theorem oneRateBox_mono {p : ℕ} (stateCenter : ℝ) (parameterCenter : Space p)
    {t t' z z' e e' : ℝ} (ht : t ≤ t') (hz : z ≤ z') (he : e ≤ e') :
    oneRateBox stateCenter parameterCenter t z e ⊆ oneRateBox stateCenter parameterCenter t' z' e' := by
  rintro x ⟨⟨s, hs, h1⟩, h2, h3⟩
  exact ⟨⟨s, hs, lt_of_lt_of_le h1 ht⟩, lt_of_lt_of_le h2 hz, lt_of_lt_of_le h3 he⟩

theorem LayerFormalEquations.mono {S : LayerSpec} {R : LayerRectification S}
    {U V : Set (OneRatePoint S.ordinaryDimension)} {t C : LayerFormalArray S}
    (h : LayerFormalEquations R V t C) (hUV : U ⊆ V) : LayerFormalEquations R U t C where
  transform_balanced j μ x hx := h.transform_balanced j μ x (hUV hx)
  drift_support j μ x hx := h.drift_support j μ x (hUV hx)
  drift_equation j μ x hx := h.drift_equation j μ x (hUV hx)
  transform_equation j μ x hx := h.transform_equation j μ x (hUV hx)

/-- Gevrey-1 fixed-side tail majorants of the canonical solution on a smaller
box and one common fast disk, chosen before every side index and slow order.
Source: `07-regular.tex:237–303`. -/
structure LayerFormalBounds {S : LayerSpec} {R : LayerRectification S}
    (X : LayerFormalSolution R) where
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
  constant : Bool → LayerTailRequest S → ℝ
  constant_positive : ∀ kind r, 0 < constant kind r
  majorant : Bool → (r : LayerTailRequest S) → ℕ → (Fin r.dimension → ℕ) → ℝ
  majorant_nonnegative : ∀ kind r j ν, 0 ≤ majorant kind r j ν
  majorizes : ∀ kind r j ν x, x ∈ oneRateBox S.base.stateCenter S.base.parameterCenter
    (4 * timeRadius) (4 * stateRadius) (4 * parameterRadius) →
    ‖(if kind then X.transform j (r.index ν) x else X.drift j (r.index ν) x)‖ ≤
      majorant kind r j ν
  summable : ∀ kind r j, Summable (fun ν => majorant kind r j ν *
    fastRadius ^ additiveFastDegree ν)
  gevrey : ∀ kind r j, (∑' ν, majorant kind r j ν * fastRadius ^ additiveFastDegree ν) ≤
    constant kind r ^ (j + 1) * (j.factorial : ℝ)

/-- Fixed-side tail majorants: pure-side contraction, finite balanced lists
and absorbed high-tail convolutions on one common fast disk, and the weighted
slow-derivative norm for the Gevrey-1 bound. Source: `07-regular.tex:237–303`. -/
theorem exists_layerFormalBounds {S : LayerSpec} {R : LayerRectification S}
    (X : LayerFormalSolution R) : Nonempty (LayerFormalBounds X) :=
  ⟨{ timeRadius := R.timeRadius / 16
     time_positive := by have := R.time_positive; positivity
     time_inside := by have := R.time_positive; linarith
     stateRadius := R.stateRadius / 16
     state_positive := by have := R.state_positive; positivity
     state_inside := by have := R.state_positive; linarith
     parameterRadius := R.parameterRadius / 16
     parameter_positive := by have := R.parameter_positive; positivity
     parameter_inside := by have := R.parameter_positive; linarith
     fastRadius := layerFastRadius R
     fast_positive := layerFastRadius_pos R
     fast_inside := layerFastRadius_inside R
     constant := fun _ r => layerTailConstant R r
     constant_positive := fun _ r => layerTailConstant_pos R r
     majorant := fun _ r j ν => layerTailMajorant R r j ν
     majorant_nonnegative := fun _ r j ν => layerTailMajorant_nonneg R r j ν
     majorizes := fun kind r j ν _ hx => norm_layerSolution_request_le R X kind r j ν hx
     summable := fun _ r j => summable_layerTailMajorant R r j
     gevrey := fun _ r j => tsum_layerTailMajorant_le R r j }⟩

/-- Assemble the frozen normalization from the canonical solution and its bounds. -/
def LayerFormalBounds.normalization {S : LayerSpec} {R : LayerRectification S}
    {X : LayerFormalSolution R} (B : LayerFormalBounds X) : LayerFormalNormalization R :=
  have hsub : oneRateBox S.base.stateCenter S.base.parameterCenter
      (4 * B.timeRadius) (4 * B.stateRadius) (4 * B.parameterRadius) ⊆ layerFormalRoom R :=
    oneRateBox_mono _ _ (by linarith [B.time_inside]) (by linarith [B.state_inside])
      (by linarith [B.parameter_inside])
  { timeRadius := B.timeRadius
    time_positive := B.time_positive
    time_inside := B.time_inside
    stateRadius := B.stateRadius
    state_positive := B.state_positive
    state_inside := B.state_inside
    parameterRadius := B.parameterRadius
    parameter_positive := B.parameter_positive
    parameter_inside := B.parameter_inside
    fastRadius := B.fastRadius
    fast_positive := B.fast_positive
    fast_inside := B.fast_inside
    transform := X.transform
    drift := X.drift
    equations := LayerFormalEquations.mono X.equations hsub
    analytic := fun kind j μ => (X.analytic kind j μ).mono hsub
    unique := fun t C h => X.unique _ (oneRateBox_isOpen _ _ _ _ _) hsub t C h
    constant := B.constant
    constant_positive := B.constant_positive
    majorant := B.majorant
    majorant_nonnegative := B.majorant_nonnegative
    majorizes := B.majorizes
    summable := B.summable
    gevrey := B.gevrey }

end Hilbert16.OneRateLayers

namespace Hilbert16.Blueprint.Packages

/-- The unique balanced/imbalanced formal normalization of the actual
rectified field, with Gevrey-1 fixed-side tail majorants.
Source: `07-regular.tex:184–303`. -/
theorem one_rate_layer_normalization_proof :
    delta% @_root_.Hilbert16.Blueprint.Packages.one_rate_layer_normalization_wiredStatement := by
  intro S R
  obtain ⟨X⟩ := Hilbert16.OneRateLayers.exists_layerFormalSolution R
  obtain ⟨B⟩ := Hilbert16.OneRateLayers.exists_layerFormalBounds X
  exact ⟨B.normalization⟩

#print axioms Hilbert16.OneRateLayers.exists_layerFormalBounds
#print axioms Hilbert16.Blueprint.Packages.one_rate_layer_normalization_proof

end Hilbert16.Blueprint.Packages
