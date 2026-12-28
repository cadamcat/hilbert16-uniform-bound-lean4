import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomGap
import Hilbert16.MixedLayers.FastSeries
/-! # Diagonal and compensated operators for inverse-slope coefficients -/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- A total-degree bound for the imbalance weight.
Source: `08-mixed.tex:1094–1103`. -/
def fastImbalanceSize (S : MixedSpec) : ℝ≥0 :=
  1 + (∑ i, ‖(S.left.intercept i : ℂ)‖₊) + ∑ i, ‖(S.right.intercept i : ℂ)‖₊

/-- Projection onto fast indices of zero imbalance.
Source: `08-mixed.tex:825–831,857–870,1111–1118`. -/
def fastBalancedPart (S : MixedSpec) (f : FastSeries (S.left.count + S.right.count)) :
    FastSeries (S.left.count + S.right.count) := by
  classical
  exact ser fun μ => if mixedChartImbalance S μ = 0 then cf f μ else 0

/-- The imbalance primitive with zero balanced coefficients.
Source: `08-mixed.tex:825–831,857–870,1111–1118`. -/
def fastOffPrimitive (S : MixedSpec) (f : FastSeries (S.left.count + S.right.count)) :
    FastSeries (S.left.count + S.right.count) := by
  classical
  exact ser fun μ => if mixedChartImbalance S μ = 0 then 0 else cf f μ / imbW S μ

/-- Division of the positive state coefficients by their degree, discarding degree zero.
Source: `08-mixed.tex:836–850,1084–1092`. -/
def stateCompensatedPrimitive {n : ℕ} (f : StateSeries n) : StateSeries n :=
  PowerSeries.mk fun m => if m = 0 then 0 else
    MvPowerSeries.C (1 / (m : ℂ)) * PowerSeries.coeff m f

/-- Bounds and identities for the operators in the finite inverse-slope recurrence.
Source: `08-mixed.tex:825–850,1084–1118`. -/
structure FastFormalOperatorBounds (S : MixedSpec) : Prop where
  /-- Source: `08-mixed.tex:1094–1103`. -/
  diagonal_radius_loss : ∀ (r R : ℝ≥0), 0 < r → r < R → ∃ K : ℝ≥0,
    ∀ (T : Set (MixedFastIndex S)) (f : FastSeries (S.left.count + S.right.count)),
      snorm T r (wderiv (imbW S) f) ≤ (K : ℝ≥0∞) * snorm T R f
  /-- Source: `08-mixed.tex:1111–1118`. -/
  balanced_bound : ∀ (T : Set (MixedFastIndex S)) (w : ℝ≥0)
    (f : FastSeries (S.left.count + S.right.count)),
      snorm T w (fastBalancedPart S f) ≤ snorm T w f
  /-- Source: `08-mixed.tex:825–831,857–870,1111–1118`. -/
  primitive_bound : ∀ (T : Set (MixedFastIndex S)) (w : ℝ≥0)
    (f : FastSeries (S.left.count + S.right.count)),
      snorm T w (fastOffPrimitive S f) ≤
        (((imbalanceGap (mixedRoomData S)).toNNReal)⁻¹ : ℝ≥0) * snorm T w f
  /-- Source: `08-mixed.tex:825–831,857–870`. -/
  diagonal_inverse : ∀ f : FastSeries (S.left.count + S.right.count),
    wderiv (imbW S) (fastOffPrimitive S f) = f - fastBalancedPart S f ∧
      fastBalancedPart S (wderiv (imbW S) f) = 0 ∧
      fastBalancedPart S (fastOffPrimitive S f) = 0
  /-- Source: `08-mixed.tex:1084–1092`. -/
  compensated_inverse : ∀ f : StateSeries (S.left.count + S.right.count),
    PowerSeries.coeff 0 (stateCompensatedPrimitive f) = 0 ∧
      PowerSeries.X * PowerSeries.derivative (stateCompensatedPrimitive f) =
        f - PowerSeries.C (PowerSeries.coeff 0 f)
  /-- Source: `08-mixed.tex:1084–1092`. -/
  compensated_bound : ∀ (T : Set (MixedFastIndex S)) (w r : ℝ≥0)
    (f : StateSeries (S.left.count + S.right.count)),
      jnorm T w r (stateCompensatedPrimitive f) ≤ jnorm T w r f
  /-- Source: `08-mixed.tex:841–850,1084–1109`. -/
  compensated_product_bound : ∀ (T : Set (MixedFastIndex S)), IsLowerSet T →
    ∀ (w r : ℝ≥0), 0 < r → ∀ (g f : StateSeries (S.left.count + S.right.count)),
      jnorm T w r (stateCompensatedPrimitive (g * PowerSeries.derivative f)) ≤
        2 * (r : ℝ≥0∞)⁻¹ * jnorm T w r g * jnorm T w r f
  /-- Source: `08-mixed.tex:841–850,1084–1092`. -/
  constant_product_bound : ∀ (T : Set (MixedFastIndex S)), IsLowerSet T →
    ∀ (w r : ℝ≥0), 0 < r → ∀ (g f : StateSeries (S.left.count + S.right.count)),
      snorm T w (PowerSeries.coeff 0 (g * PowerSeries.derivative f)) ≤
        (r : ℝ≥0∞)⁻¹ * jnorm T w r g * jnorm T w r f

end Hilbert16.MixedLayers
