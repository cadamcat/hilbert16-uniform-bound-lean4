import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
/-! # Layer coordinates for the local residual additive field

A coordinate permutation puts the independent local field in the standard
one-rate order. The physical profile factors and ordinary controls are
unchanged. Source: 10-terminal.tex:521–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable (S : AdditiveBSpec)

abbrev LayerArgs (𝕜 : Type*) := Fin (1 + S.left.count + S.right.count + 1 + parameterCount S) → 𝕜

def layerPack {𝕜 : Type*} (t : 𝕜) (E : Fin S.left.count → 𝕜)
    (H : Fin S.right.count → 𝕜) (z : 𝕜) (α : Fin (parameterCount S) → 𝕜) : LayerArgs S 𝕜 :=
  Fin.append (Fin.append (Fin.append (Fin.append (fun _ : Fin 1 => t) E) H)
    (fun _ : Fin 1 => z)) α

def layerTime {𝕜 : Type*} (x : LayerArgs S 𝕜) : 𝕜 :=
  x (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (0 : Fin 1)))))
def layerLeft {𝕜 : Type*} (x : LayerArgs S 𝕜) (i : Fin S.left.count) : 𝕜 :=
  x (Fin.castAdd _ (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd 1 i))))
def layerRight {𝕜 : Type*} (x : LayerArgs S 𝕜) (i : Fin S.right.count) : 𝕜 :=
  x (Fin.castAdd _ (Fin.castAdd _ (Fin.natAdd (1 + S.left.count) i)))
def layerState {𝕜 : Type*} (x : LayerArgs S 𝕜) : 𝕜 :=
  x (Fin.castAdd _ (Fin.natAdd (1 + S.left.count + S.right.count) (0 : Fin 1)))
def layerOrdinary {𝕜 : Type*} (x : LayerArgs S 𝕜) (i : Fin (parameterCount S)) : 𝕜 :=
  x (Fin.natAdd (1 + S.left.count + S.right.count + 1) i)

/-- Only the positions of the independent coordinates change. -/
def toSlow {𝕜 : Type*} (x : LayerArgs S 𝕜) : Args S 𝕜 :=
  Fin.append ![layerTime S x, layerState S x]
    (Fin.append (Fin.append (layerLeft S x) (layerRight S x)) (layerOrdinary S x))

theorem toSlow_layerPack {𝕜 : Type*} (t : 𝕜) (E : Fin S.left.count → 𝕜)
    (H : Fin S.right.count → 𝕜) (z : 𝕜) (α : Fin (parameterCount S) → 𝕜) :
    toSlow S (layerPack S t E H z α) =
      Fin.append ![t, z] (Fin.append (Fin.append E H) α) := by
  unfold toSlow
  have ht : layerTime S (layerPack S t E H z α) = t := by simp [layerTime, layerPack]
  have hz : layerState S (layerPack S t E H z α) = z := by simp [layerState, layerPack]
  have hE : layerLeft S (layerPack S t E H z α) = E := by ext i; simp [layerLeft, layerPack]
  have hH : layerRight S (layerPack S t E H z α) = H := by ext i; simp [layerRight, layerPack]
  have hα : layerOrdinary S (layerPack S t E H z α) = α := by ext i; simp [layerOrdinary, layerPack]
  rw [ht, hz, hE, hH, hα]

theorem analyticAt_toSlow (x : LayerArgs S ℂ) : AnalyticAt ℂ (toSlow S) x := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · fin_cases i <;> simp only [toSlow, Fin.append_left, Matrix.cons_val_zero,
      Matrix.cons_val_one, layerTime, layerState] <;>
      exact (ContinuousLinearMap.proj _ : LayerArgs S ℂ →L[ℂ] ℂ).analyticAt x
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [toSlow, Fin.append_right, Fin.append_left, layerLeft]
        exact (ContinuousLinearMap.proj _ : LayerArgs S ℂ →L[ℂ] ℂ).analyticAt x
      · simp only [toSlow, Fin.append_right, Fin.append_left, layerRight]
        exact (ContinuousLinearMap.proj _ : LayerArgs S ℂ →L[ℂ] ℂ).analyticAt x
    · simp only [toSlow, Fin.append_right, layerOrdinary]
      exact (ContinuousLinearMap.proj _ : LayerArgs S ℂ →L[ℂ] ℂ).analyticAt x

theorem toSlow_real (x : LayerArgs S ℝ) :
    toSlow S (complexify x) = complexify (toSlow S x) := by
  ext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · fin_cases i <;> simp [toSlow, complexify, layerTime, layerState]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [toSlow, complexify, layerLeft]
      · simp [toSlow, complexify, layerRight]
    · simp [toSlow, complexify, layerOrdinary]

/-- The same bounded holomorphic field in the standard one-rate argument order. -/
def layerField (reference : ℝ) : BoundedAnalyticField
    (1 + S.left.count + S.right.count + 1 + parameterCount S) where
  domain := toSlow S ⁻¹' (field S reference).domain
  domain_open := (field S reference).domain_open.preimage
    (continuous_iff_continuousAt.mpr fun x => (analyticAt_toSlow S x).continuousAt)
  value := fun x => (field S reference).value (toSlow S x)
  analytic := fun x hx => ((field S reference).analytic _ hx).comp (analyticAt_toSlow S x)
  bound := (field S reference).bound
  bound_positive := (field S reference).bound_positive
  bounded := fun x hx => (field S reference).bounded _ hx
  real_values := fun x hx => by
    change ((field S reference).value (toSlow S (complexify x))).im = 0
    rw [toSlow_real]
    exact (field S reference).real_values _ (by
      change complexify (toSlow S x) ∈ (field S reference).domain
      rw [← toSlow_real S x]
      exact hx)

theorem layerField_zero (reference : ℝ) (t z : ℂ) (α : ComplexSpace (parameterCount S)) :
    (layerField S reference).value (layerPack S t 0 0 z α) = 0 := by
  change value S reference (toSlow S (layerPack S t 0 0 z α)) = 0
  apply value_zero S reference
  · rw [toSlow_layerPack]
    ext i
    simp [left]
  · rw [toSlow_layerPack]
    ext i
    simp [right]

end Hilbert16.RawPackets.AdditiveBActionNormalization
