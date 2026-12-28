import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.TerminalAnnuli.ZeroBase
import Hilbert16.TerminalModels.HolomorphicStableRoom
/-! # The zero-base specification of the rectified layer field -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels
namespace LayerRectified

variable (S : LayerSpec)

abbrev LayerArgs (𝕜 : Type*) := Fin (1 + S.left.count + S.right.count + 1 + (S.ordinaryDimension + 1)) → 𝕜

def layerPack {𝕜 : Type*} (t : 𝕜) (E : Fin S.left.count → 𝕜)
    (H : Fin S.right.count → 𝕜) (z : 𝕜) (α : Fin (S.ordinaryDimension + 1) → 𝕜) : LayerArgs S 𝕜 :=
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
def layerOrdinary {𝕜 : Type*} (x : LayerArgs S 𝕜) (i : Fin (S.ordinaryDimension + 1)) : 𝕜 :=
  x (Fin.natAdd (1 + S.left.count + S.right.count + 1) i)

/-- Only the positions of the independent coordinates change. -/
def toSlow {𝕜 : Type*} (x : LayerArgs S 𝕜) : LayerRectifiedArgs S 𝕜 :=
  Fin.append ![layerTime S x, layerState S x]
    (Fin.append (Fin.append (layerLeft S x) (layerRight S x)) (layerOrdinary S x))

theorem toSlow_layerPack {𝕜 : Type*} (t : 𝕜) (E : Fin S.left.count → 𝕜)
    (H : Fin S.right.count → 𝕜) (z : 𝕜) (α : Fin (S.ordinaryDimension + 1) → 𝕜) :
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


end LayerRectified

variable {S : LayerSpec} {η : Space S.ordinaryDimension}
  {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ}

/-- The bounded field retains its exact value under the coordinate
permutation to independent one-rate arguments.
Source: 07-regular.tex:68–81; 10-terminal.tex:846–889. -/
def LayerRectifiedFieldRoom.layerField (R : LayerRectifiedFieldRoom S η W V) :
    BoundedAnalyticField (1 + S.left.count + S.right.count + 1 + (S.ordinaryDimension + 1)) where
  domain := LayerRectified.toSlow S ⁻¹' R.field.domain
  domain_open := R.field.domain_open.preimage
    (continuous_iff_continuousAt.mpr fun x => (LayerRectified.analyticAt_toSlow S x).continuousAt)
  value := fun x => R.field.value (LayerRectified.toSlow S x)
  analytic := fun x hx => (R.field.analytic _ hx).comp (LayerRectified.analyticAt_toSlow S x)
  bound := R.field.bound
  bound_positive := R.field.bound_positive
  bounded := fun x hx => R.field.bounded _ hx
  real_values := fun x hx => by
    change (R.field.value (LayerRectified.toSlow S (complexify x))).im = 0
    rw [LayerRectified.toSlow_real]
    exact R.field.real_values _ (by
      change complexify (LayerRectified.toSlow S x) ∈ R.field.domain
      rw [← LayerRectified.toSlow_real S x]
      exact hx)

theorem LayerRectifiedFieldRoom.layerField_zero (R : LayerRectifiedFieldRoom S η W V)
    (t y : ℂ) (α : ComplexSpace (S.ordinaryDimension + 1)) :
    R.layerField.value (LayerRectified.layerPack S t 0 0 y α) = 0 := by
  change R.field.value (LayerRectified.toSlow S (LayerRectified.layerPack S t 0 0 y α)) = 0
  rw [R.value, LayerRectified.toSlow_layerPack]
  exact layerRectifiedValue_zero S V t y α

private theorem rectified_combined_room (ρ : ℝ) (hρ : 0 < ρ)
    (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count)
    (α : ComplexSpace (S.ordinaryDimension + 1)) (hE : ‖E‖ < ρ) (hH : ‖H‖ < ρ)
    (hα : ‖α - complexify (layerRectifiedParameter η 0)‖ < ρ) :
    ‖Fin.append (Fin.append E H) α - complexify (layerRectifiedCenter S η)‖ < ρ := by
  apply (pi_norm_lt_iff hρ).mpr
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Pi.sub_apply, layerRectifiedCenter, complexify, Fin.append_left,
        Pi.zero_apply, Complex.ofReal_zero, sub_zero] using (norm_le_pi_norm E i).trans_lt hE
    · simpa only [Pi.sub_apply, layerRectifiedCenter, complexify, Fin.append_left, Fin.append_right,
        Pi.zero_apply, Complex.ofReal_zero, sub_zero] using (norm_le_pi_norm H i).trans_lt hH
  · simpa only [Pi.sub_apply, layerRectifiedCenter, complexify, Fin.append_right] using
      (norm_le_pi_norm (α - complexify (layerRectifiedParameter η 0)) i).trans_lt hα

/-- The rectified field gives a zero-base one-rate specification with the
same charge lists and independent time shift in its ordinary parameters.
Source: 07-regular.tex:68–81; 10-terminal.tex:973–1029. -/
def LayerRectifiedFieldRoom.spec (R : LayerRectifiedFieldRoom S η W V) : LayerSpec where
  left := S.left
  right := S.right
  ordinaryDimension := S.ordinaryDimension + 1
  base := Hilbert16.TerminalAnnuli.zeroBase (S.ordinaryDimension + 1) 0 (R.radius / 4)
    (R.radius / 4) (by linarith [R.radius_positive]) (by linarith [R.radius_positive])
    (layerRectifiedParameter η 0) (R.radius / 4) (by linarith [R.radius_positive])
  field := R.layerField
  profileRadius := R.radius / 4
  profileRadius_positive := by linarith [R.radius_positive]
  zero_layers := R.layerField_zero
  larger_room := by
    intro t z E H α ht hE hH hz hα
    change ∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < R.radius / 4 at ht
    change ‖z - (0 : ℂ)‖ < R.radius / 4 + 2 * (R.radius / 4) at hz
    change ‖α - complexify (layerRectifiedParameter η 0)‖ < R.radius / 4 at hα
    change LayerRectified.toSlow S (LayerRectified.layerPack S t E H z α) ∈ R.field.domain
    rw [LayerRectified.toSlow_layerPack]
    have heq : Fin.append ![t, z] (Fin.append (Fin.append E H) α) =
        complexSlowArgument (Fin.append (Fin.append E H) α) t z := layerRectifiedPack_slow S t z E H α
    rw [heq]
    apply R.room t z (Fin.append (Fin.append E H) α)
    · obtain ⟨s, hs, hts⟩ := ht
      exact ⟨s, hs, hts.trans (by linarith [R.radius_positive])⟩
    · have hstate : ‖z‖ < R.radius / 4 + 2 * (R.radius / 4) := by simpa using hz
      linarith [R.radius_positive]
    · exact rectified_combined_room R.radius R.radius_positive E H α
        (hE.trans (by linarith [R.radius_positive]))
        (hH.trans (by linarith [R.radius_positive]))
        (hα.trans (by linarith [R.radius_positive]))

theorem LayerRectifiedFieldRoom.spec_base_zero (R : LayerRectifiedFieldRoom S η W V)
    (x : Space (1 + 1 + R.spec.ordinaryDimension)) : R.spec.base.field.realValue x = 0 :=
  Hilbert16.TerminalAnnuli.zeroBase_field _ _ _ _ _ _ _ _ _ x

end Hilbert16.RawPackets
