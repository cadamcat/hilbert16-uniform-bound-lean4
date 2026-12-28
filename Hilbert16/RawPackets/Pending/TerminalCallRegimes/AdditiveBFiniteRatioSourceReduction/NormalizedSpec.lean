import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.HolomorphicField
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.LayerCoordinates
import Hilbert16.TerminalAnnuli.ZeroBase
import Hilbert16.TerminalModels.HolomorphicStableRoom
/-! # A one-rate specification for local residual additive action

The zero-base specification keeps the original weighted layers and all
ordinary parameters independent on a fixed complex product room.
Source: 10-terminal.tex:521–555,973–1029.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable (S : AdditiveBSpec)

def normalCenter (χ : Space S.slow.count) (η : Space S.ordinaryDimension) (δ M : ℝ) :
    Space (parameterCount S) := Fin.append (Fin.append χ η) ![δ, M]

/-- The complex room is chosen from the original field at a fixed finite
ratio and ordinary baseline, before choosing a numerical kernel room. -/
structure SegmentFieldRoom (reference : ℝ) (χ : Space S.slow.count)
    (η : Space S.ordinaryDimension) (δ M : ℝ) where
  radius : ℝ
  radius_positive : 0 < radius
  room : ∀ (t v : ℂ) (α : ComplexSpace (ordinaryCount S)),
    (∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < radius) → ‖v‖ < radius →
    ‖α - complexify (center S χ η δ M)‖ < radius →
      complexSlowArgument α t v ∈ (field S reference).domain

theorem segmentFieldRoom_exists (reference : ℝ) (χ : Space S.slow.count)
    (η : Space S.ordinaryDimension) (δ M : ℝ)
    (hreference : |reference - S.stateCenter| < S.stateRadius)
    (hχ : ‖χ‖ < S.profileRadius) (hη : ‖η - S.parameterCenter‖ < S.parameterRadius)
    (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) :
    Nonempty (SegmentFieldRoom S reference χ η δ M) := by
  obtain ⟨ρ, hρ, hroom⟩ := field_room S reference χ η δ M hreference hχ hη hδ hM
  exact ⟨⟨ρ, hρ, hroom⟩⟩

private theorem combined_room (χ : Space S.slow.count) (η : Space S.ordinaryDimension)
    (δ M ρ : ℝ) (hρ : 0 < ρ) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count)
    (α : ComplexSpace (parameterCount S)) (hE : ‖E‖ < ρ) (hH : ‖H‖ < ρ)
    (hα : ‖α - complexify (normalCenter S χ η δ M)‖ < ρ) :
    ‖Fin.append (Fin.append E H) α - complexify (center S χ η δ M)‖ < ρ := by
  apply (pi_norm_lt_iff hρ).mpr
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Pi.sub_apply, center, complexify, Fin.append_left, Pi.zero_apply,
        Complex.ofReal_zero, sub_zero] using (norm_le_pi_norm E i).trans_lt hE
    · simpa only [Pi.sub_apply, center, complexify, Fin.append_left, Fin.append_right,
        Pi.zero_apply, Complex.ofReal_zero, sub_zero] using (norm_le_pi_norm H i).trans_lt hH
  · simpa only [Pi.sub_apply, center, normalCenter, complexify, Fin.append_right] using
      (norm_le_pi_norm (α - complexify (normalCenter S χ η δ M)) i).trans_lt hα

variable {S}

/-- The local field is a genuine zero-base one-rate model on independent
layer and ordinary boxes. Its real state is measured from the fixed original
reference state. -/
def SegmentFieldRoom.spec {reference : ℝ} {χ : Space S.slow.count}
    {η : Space S.ordinaryDimension} {δ M : ℝ} (R : SegmentFieldRoom S reference χ η δ M) :
    LayerSpec where
  left := S.left
  right := S.right
  ordinaryDimension := parameterCount S
  base := Hilbert16.TerminalAnnuli.zeroBase (parameterCount S) 0 (R.radius / 4)
    (R.radius / 4) (by linarith [R.radius_positive]) (by linarith [R.radius_positive])
    (normalCenter S χ η δ M) (R.radius / 4) (by linarith [R.radius_positive])
  field := layerField S reference
  profileRadius := R.radius / 4
  profileRadius_positive := by linarith [R.radius_positive]
  zero_layers := layerField_zero S reference
  larger_room := by
    intro t z E H α ht hE hH hz hα
    change ∃ s ∈ Icc (0 : ℝ) 1, ‖t - (s : ℂ)‖ < R.radius / 4 at ht
    change ‖z - (0 : ℂ)‖ < R.radius / 4 + 2 * (R.radius / 4) at hz
    change ‖α - complexify (normalCenter S χ η δ M)‖ < R.radius / 4 at hα
    change toSlow S (layerPack S t E H z α) ∈ (field S reference).domain
    rw [toSlow_layerPack]
    have heq : Fin.append ![t, z] (Fin.append (Fin.append E H) α) =
        complexSlowArgument (Fin.append (Fin.append E H) α) t z := by
      ext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · fin_cases i <;> simp [complexSlowArgument] <;> rfl
      · simp only [complexSlowArgument, Fin.append_right]
    rw [heq]
    apply R.room t z (Fin.append (Fin.append E H) α)
    · obtain ⟨s, hs, hts⟩ := ht
      exact ⟨s, hs, hts.trans (by linarith [R.radius_positive])⟩
    · have hstate : ‖z‖ < R.radius / 4 + 2 * (R.radius / 4) := by simpa using hz
      linarith [R.radius_positive]
    · exact combined_room S χ η δ M R.radius R.radius_positive E H α
        (hE.trans (by linarith [R.radius_positive]))
        (hH.trans (by linarith [R.radius_positive]))
        (hα.trans (by linarith [R.radius_positive]))

theorem SegmentFieldRoom.spec_base_zero {reference : ℝ} {χ : Space S.slow.count}
    {η : Space S.ordinaryDimension} {δ M : ℝ} (R : SegmentFieldRoom S reference χ η δ M)
    (x : Space (1 + 1 + R.spec.ordinaryDimension)) : R.spec.base.field.realValue x = 0 :=
  Hilbert16.TerminalAnnuli.zeroBase_field _ _ _ _ _ _ _ _ _ x

end Hilbert16.RawPackets.AdditiveBActionNormalization
