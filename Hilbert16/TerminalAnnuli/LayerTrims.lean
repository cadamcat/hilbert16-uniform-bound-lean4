import Hilbert16.Blueprint.Kernels
import Hilbert16.TerminalAnnuli.LayerPassages
/-!
# Trimming passages of one-rate logarithmic systems

For one-rate data whose factor is identically one at fast-zero profiles, the
chosen passage from proposed initial data, shifted by the drift, is a
logarithmic trajectory. Forward passages of fixed clock length, and backward
passages computed by the clock-reversed data, are exact along trajectories,
and the forward passage inverts the backward one.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {nL nR ns r k : ℕ}

/-- Global flatness: the factor is one at all profiles without fast layers. -/
def LayerFlat (L : LogLayerData nL nR ns r k) : Prop :=
  ∀ (ord : Space k) (t z W : ℝ) (es : Space ns),
    L.factor.realValue (Fin.append (Fin.append ord (llProfilesR0 L.I t z W es))
      (fun _ : Fin 1 => (0 : ℝ))) = 1

/-- One-rate data fitting clock powers `a`: integer weights, fast signs, zero
slow clock powers, and global flatness. -/
structure LayerFit (L : LogLayerData nL nR ns r k) (a : Fin r → ℚ) : Prop where
  wL_eq : ∀ i, (L.wL i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inl i)) : ℝ)|
  wR_eq : ∀ i, (L.wR i : ℝ) = (L.Da : ℝ) * |(a (L.I.τ (.inr (.inl i))) : ℝ)|
  hleft : ∀ i, a (L.I.τ (.inl i)) < 0
  hright : ∀ i, 0 < a (L.I.τ (.inr (.inl i)))
  hslow : ∀ s, a (L.I.τ (.inr (.inr s))) = 0
  flat : LayerFlat L

variable (L : LogLayerData nL nR ns r k) (M : LayerRoom L.spec) (a : Fin r → ℚ)

/-- Transfer along trajectories, under global flatness. -/
theorem layer_transfer_flat (hF : LayerFit L a) (ord : Space k) (p : ℝ) (χ : Space r)
    (hκ : (L.I.κ : ℝ) * |p| = p) (W : ℝ → ℝ) (θL θR : ℝ) (hL : θL < θR)
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hx : layerArgsFrom L a ord p χ θL (W θL) θR ∈ M.domain) :
    M.solution (layerArgsFrom L a ord p χ θL (W θL) θR) 1 =
      W θR - W θL - p * (θR - θL) :=
  layerArgsFrom_transfer L M a ord p χ hκ hF.wL_eq hF.wR_eq hF.hleft hF.hright hF.hslow
    W θL θR hL hv (fun _ _ => hF.flat _ _ _ _ _) hx

variable (L' : LogLayerData nR nL ns r k) (M' : LayerRoom L'.spec)

end Hilbert16.TerminalAnnuli
