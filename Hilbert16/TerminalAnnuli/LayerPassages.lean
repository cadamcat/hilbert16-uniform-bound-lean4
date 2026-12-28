import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerRecovery
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# One-rate passages end at the normalized displacement

Along a logarithmic trajectory with admitted one-rate layer arguments, the
chosen layer passage ends at the normalized state displacement. The same
holds for arguments built by `layerArgsFrom`, whose clock ratio and slow
amplitudes are discharged by the signing identity and profile unfolding.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR ns r k : ℕ}

/-- The chosen one-rate passage ends at the normalized displacement. -/
theorem layer_transfer_eq (L : LogLayerData nL nR ns r k) (M : LayerRoom L.spec)
    (a : Fin r → ℚ) (ord : Space k) (p : ℝ) (χ : Space r)
    (hκ : (L.I.κ : ℝ) * |p| = p)
    (wL_eq : ∀ i, (L.wL i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inl i)) : ℝ)|)
    (wR_eq : ∀ i, (L.wR i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inr (.inl i))) : ℝ)|)
    (hleft : ∀ i, a (L.I.τ (.inl i)) < 0)
    (hright : ∀ i, 0 < a (L.I.τ (.inr (.inl i))))
    (hslow : ∀ s, a (L.I.τ (.inr (.inr s))) = 0)
    (W : ℝ → ℝ) (θL Llen : ℝ) (hL : 0 < Llen)
    (es : Space ns)
    (hxs : es = fun s => logTrajProfiles a L.I.β χ θL (W θL) (L.I.τ (.inr (.inr s))))
    (hv : ∀ θ ∈ Icc θL (θL + Llen), HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) 1, L.factor.realValue (Fin.append (Fin.append ord
      (llProfilesR0 L.I t (W (θL + Llen * t) - W θL - p * Llen * t) (|p| * Llen) es))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (x : LayerPoint L.spec) (hx : x ∈ M.domain)
    (hxq : layerRate _ _ _ x = Llen / (L.Da : ℝ))
    (hxE : layerLeft _ _ _ x = fun i => logTrajProfiles a L.I.β χ θL (W θL)
      (L.I.τ (.inl i)))
    (hxH : layerRight _ _ _ x = fun i =>
      logTrajProfiles a L.I.β χ (θL + Llen) (W (θL + Llen)) (L.I.τ (.inr (.inl i))) *
        Real.exp (-((L.I.β (L.I.τ (.inr (.inl i)))) : ℝ) *
          (W (θL + Llen) - W θL - p * Llen)))
    (hxP : layerParam _ _ _ x = layerPar ord p es (|p| * Llen))
    (hxz : layerInput _ _ _ x = 0) :
    M.solution x 1 = W (θL + Llen) - W θL - p * Llen := by
  have hy := log_layer_recovery L a L.I.β χ ord p rfl hκ wL_eq wR_eq hleft hright
    hslow W θL Llen hL es hxs hv hΦ0 x hxq hxE hxH hxP
  have heq := M.actual_unique x hx (fun t => W (θL + Llen * t) - W θL - p * Llen * t)
    (by simp [hxz]) hy
  have h1 := heq (right_mem_Icc.mpr zero_le_one)
  simp only [mul_one] at h1
  exact h1.symm

/-- Transfer for arguments built by `layerArgsFrom`. -/
theorem layerArgsFrom_transfer (L : LogLayerData nL nR ns r k) (M : LayerRoom L.spec)
    (a : Fin r → ℚ) (ord : Space k) (p : ℝ) (χ : Space r)
    (hκ : (L.I.κ : ℝ) * |p| = p)
    (wL_eq : ∀ i, (L.wL i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inl i)) : ℝ)|)
    (wR_eq : ∀ i, (L.wR i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inr (.inl i))) : ℝ)|)
    (hleft : ∀ i, a (L.I.τ (.inl i)) < 0)
    (hright : ∀ i, 0 < a (L.I.τ (.inr (.inl i))))
    (hslow : ∀ s, a (L.I.τ (.inr (.inr s))) = 0)
    (W : ℝ → ℝ) (θL θR : ℝ) (hL : θL < θR)
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) 1, L.factor.realValue (Fin.append (Fin.append ord
      (llProfilesR0 L.I t (W (θL + (θR - θL) * t) - W θL - p * (θR - θL) * t)
        (|p| * (θR - θL))
        (fun s => χ (L.I.τ (.inr (.inr s))) *
          Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL +
            ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * (W θL)))))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (hx : layerArgsFrom L a ord p χ θL (W θL) θR ∈ M.domain) :
    M.solution (layerArgsFrom L a ord p χ θL (W θL) θR) 1 =
      W θR - W θL - p * (θR - θL) := by
  have hLpos : 0 < θR - θL := sub_pos.mpr hL
  have hθ : θL + (θR - θL) = θR := by ring
  have hv' : ∀ θ ∈ Icc θL (θL + (θR - θL)), HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ := by
    rw [hθ]; exact hv
  have hxs : (fun s => χ (L.I.τ (.inr (.inr s))) *
      Real.exp ((a (L.I.τ (.inr (.inr s))) : ℝ) * θL +
        ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * (W θL))) =
      fun s => logTrajProfiles a L.I.β χ θL (W θL) (L.I.τ (.inr (.inr s))) := by
    funext s; rfl
  have h := layer_transfer_eq L M a ord p χ hκ wL_eq wR_eq hleft hright hslow
    W θL (θR - θL) hLpos _ hxs hv' hΦ0 _ hx
    (layerArgsFrom_rate L a ord p χ θL (W θL) θR)
    (by rw [layerArgsFrom_left L a ord p χ θL (W θL) θR]; funext i; rfl)
    (by
      rw [layerArgsFrom_right L a ord p χ θL (W θL) θR]
      funext i
      simp only [logTrajProfiles, hθ]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring)
    (by rw [layerArgsFrom_param L a ord p χ θL (W θL) θR, kappaW_eq L.I.κ p (θR - θL) hκ])
    (layerArgsFrom_input L a ord p χ θL (W θL) θR)
  rw [h, hθ]

#print axioms layer_transfer_eq
#print axioms layerArgsFrom_transfer

end Hilbert16.TerminalAnnuli
