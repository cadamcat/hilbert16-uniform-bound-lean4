import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
/-!
# Admission of one-rate passage arguments

Passage arguments are admitted by a one-rate room when the rate exceeds the
threshold, both amplitude vectors are below the room amplitude and the
ordinary parameter block is within the parameter slack of the center.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR ns r k : ℕ}

theorem layerArgsFrom_mem (L : LogLayerData nL nR ns r k) (M : LayerRoom L.spec)
    (a : Fin r → ℚ) (ord : Space k) (p : ℝ) (χ : Space r) (θL vL θR : ℝ)
    (hq : M.thr < (θR - θL) / (L.Da : ℝ))
    (hE : ∀ i, |χ (L.I.τ (.inl i)) *
      Real.exp ((a (L.I.τ (.inl i)) : ℝ) * θL + ((L.I.β (L.I.τ (.inl i))) : ℝ) * vL)| < M.amp)
    (hH : ∀ i, |χ (L.I.τ (.inr (.inl i))) *
        Real.exp ((a (L.I.τ (.inr (.inl i))) : ℝ) * θR +
          ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * vL +
          ((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) * (p * (θR - θL)))| < M.amp)
    (hη : ‖layerPar ord p
      (fun s => χ (L.I.τ (.inr (.inr s))) *
        Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL +
          ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * vL))
      ((L.I.κ : ℝ) * p * (θR - θL)) - L.parameterCenter‖ < M.pSlack) :
    layerArgsFrom L a ord p χ θL vL θR ∈ M.domain := by
  have hamp := M.amp_pos
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show M.thr < layerRate _ _ _ _
    rw [layerArgsFrom_rate]; exact hq
  · show ‖layerLeft _ _ _ _‖ < M.amp
    rw [layerArgsFrom_left]
    exact (pi_norm_lt_iff hamp).mpr fun i => by rw [Real.norm_eq_abs]; exact hE i
  · show ‖layerRight _ _ _ _‖ < M.amp
    rw [layerArgsFrom_right]
    exact (pi_norm_lt_iff hamp).mpr fun i => by rw [Real.norm_eq_abs]; exact hH i
  · show |layerInput _ _ _ _ - L.spec.base.stateCenter| < M.inRad
    rw [layerArgsFrom_input]
    show |(0 : ℝ) - 0| < M.inRad
    simp [M.inRad_pos]
  · show ‖layerParam _ _ _ _ - L.spec.base.parameterCenter‖ < M.pSlack
    rw [layerArgsFrom_param]; exact hη

#print axioms layerArgsFrom_mem

end Hilbert16.TerminalAnnuli
