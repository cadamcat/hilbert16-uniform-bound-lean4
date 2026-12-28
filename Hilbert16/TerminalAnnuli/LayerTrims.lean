import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerInverse
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerPassages
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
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

/-- The drift-shifted chosen passage. -/
def layerPassW (ord : Space k) (p : ℝ) (χ : Space r) (θL vL θR : ℝ) (ϑ : ℝ) : ℝ :=
  vL + p * (ϑ - θL) + M.solution (layerArgsFrom L a ord p χ θL vL θR) ((ϑ - θL) / (θR - θL))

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

/-- The drift-shifted chosen passage is a logarithmic trajectory. -/
theorem layerPassW_deriv (hF : LayerFit L a) (ord : Space k) (p : ℝ) (χ : Space r)
    (hκ : (L.I.κ : ℝ) * |p| = p) (θL vL θR : ℝ) (hL : θL < θR)
    (hx : layerArgsFrom L a ord p χ θL vL θR ∈ M.domain) :
    ∀ ϑ ∈ Icc θL θR, HasDerivAt (layerPassW L M a ord p χ θL vL θR)
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ ϑ (layerPassW L M a ord p χ θL vL θR ϑ)))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
  have hLpos : 0 < θR - θL := sub_pos.mpr hL
  have hθ : θL + (θR - θL) = θR := by ring
  have h := log_layer_inverse_recovery L M a ord p χ hF.wL_eq hF.wR_eq hF.hleft hF.hright
    hF.hslow θL vL (θR - θL) hLpos _ rfl hκ _ hx (fun t _ => hF.flat _ _ _ _ _)
    (layerArgsFrom_rate L a ord p χ θL vL θR)
    (layerArgsFrom_left L a ord p χ θL vL θR)
    (by rw [layerArgsFrom_right, hθ])
    (by rw [layerArgsFrom_param, kappaW_eq _ _ _ hκ])
  intro ϑ hϑ
  exact h ϑ (by rw [hθ]; exact hϑ)

theorem layerPassW_left (ord : Space k) (p : ℝ) (χ : Space r) (θL vL θR : ℝ)
    (hx : layerArgsFrom L a ord p χ θL vL θR ∈ M.domain) :
    layerPassW L M a ord p χ θL vL θR θL = vL := by
  simp only [layerPassW, sub_self, mul_zero, add_zero, zero_div]
  rw [(M.solution_spec _ hx).1, layerArgsFrom_input]
  ring

theorem layerPassW_right (ord : Space k) (p : ℝ) (χ : Space r) (θL vL θR : ℝ)
    (hL : θL < θR) :
    layerPassW L M a ord p χ θL vL θR θR =
      vL + p * (θR - θL) + M.solution (layerArgsFrom L a ord p χ θL vL θR) 1 := by
  simp only [layerPassW, div_self (sub_pos.mpr hL).ne']

/-- The forward passage over clock length `Δ`. -/
def layerFwd (Δ : ℝ) (ord : Space k) (p : ℝ) (χ : Space r) (θ v : ℝ) : ℝ :=
  v + p * Δ + M.kernel.transfer (layerArgsFrom L a ord p χ θ v (θ + Δ))

/-- The backward passage over clock length `Δ`, computed by reversed data. -/
def layerBwd (Δ : ℝ) (ord : Space k) (p : ℝ) (χ : Space r) (θ v : ℝ) : ℝ :=
  v + (-p) * Δ + M.kernel.transfer
    (layerArgsFrom L (fun j => -a j) ord (-p) χ (-θ) v (-θ + Δ))

theorem logTrajProfiles_neg (β : Fin r → ℚ) (χ : Space r) (ϑ v : ℝ) :
    logTrajProfiles (fun j => -a j) β χ ϑ v = logTrajProfiles a β χ (-ϑ) v := by
  funext j
  simp only [logTrajProfiles]
  push_cast
  ring_nf

/-- The forward passage is exact along trajectories. -/
theorem layerFwd_exact (hF : LayerFit L a) (Δ : ℝ) (hΔ : 0 < Δ) (ord : Space k) (p : ℝ)
    (χ : Space r) (hκ : (L.I.κ : ℝ) * |p| = p) (W : ℝ → ℝ) (θ : ℝ)
    (hv : ∀ ϑ ∈ Icc θ (θ + Δ), HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ)
    (hx : layerArgsFrom L a ord p χ θ (W θ) (θ + Δ) ∈ M.domain) :
    layerFwd L M a Δ ord p χ θ (W θ) = W (θ + Δ) := by
  have h := layer_transfer_flat L M a hF ord p χ hκ W θ (θ + Δ) (by linarith) hv hx
  unfold layerFwd
  rw [M.kernel_transfer, h]
  ring

variable (L' : LogLayerData nR nL ns r k) (M' : LayerRoom L'.spec)

/-- Reversed trajectories. -/
theorem layer_trajectory_reverse (hβ : L'.I.β = L.I.β) (hfac : L'.factor = L.factor)
    (ord : Space k) (p : ℝ) (χ : Space r) (W : ℝ → ℝ) (θ₁ θ₂ : ℝ)
    (hv : ∀ ϑ ∈ Icc θ₁ θ₂, HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ) :
    ∀ ϑ ∈ Icc (-θ₂) (-θ₁), HasDerivAt (fun ϑ => W (-ϑ))
      ((-p) * L'.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles (fun j => -a j) L'.I.β χ ϑ (W (-ϑ))))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
  intro ϑ hϑ
  have h0 := (hv (-ϑ) ⟨by linarith [hϑ.2], by linarith [hϑ.1]⟩).comp ϑ (hasDerivAt_neg ϑ)
  have h : HasDerivAt (fun ϑ => W (-ϑ)) _ ϑ := h0
  rw [hβ, hfac, logTrajProfiles_neg]
  convert h using 1
  ring

/-- The backward passage is exact along trajectories. -/
theorem layerBwd_exact (hF' : LayerFit L' (fun j => -a j)) (hβ : L'.I.β = L.I.β)
    (hfac : L'.factor = L.factor) (Δ : ℝ) (hΔ : 0 < Δ) (ord : Space k) (p : ℝ)
    (χ : Space r) (hκ' : (L'.I.κ : ℝ) * |-p| = -p) (W : ℝ → ℝ) (θ : ℝ)
    (hv : ∀ ϑ ∈ Icc (θ - Δ) θ, HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ)
    (hx : layerArgsFrom L' (fun j => -a j) ord (-p) χ (-θ) (W θ) (-θ + Δ) ∈ M'.domain) :
    layerBwd L' M' a Δ ord p χ θ (W θ) = W (θ - Δ) := by
  have hrev := layer_trajectory_reverse L a L' hβ hfac ord p χ W (θ - Δ) θ hv
  have hv' : ∀ ϑ ∈ Icc (-θ) (-θ + Δ), HasDerivAt (fun ϑ => W (-ϑ))
      ((-p) * L'.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles (fun j => -a j) L'.I.β χ ϑ (W (-ϑ))))
        (fun _ : Fin 1 => (0 : ℝ)))) ϑ := fun ϑ hϑ =>
    hrev ϑ ⟨hϑ.1, by linarith [hϑ.2]⟩
  have hx' : layerArgsFrom L' (fun j => -a j) ord (-p) χ (-θ) ((fun ϑ => W (-ϑ)) (-θ))
      (-θ + Δ) ∈ M'.domain := by simpa using hx
  have h := layer_transfer_flat L' M' (fun j => -a j) hF' ord (-p) χ hκ' (fun ϑ => W (-ϑ))
    (-θ) (-θ + Δ) (by linarith) hv' hx'
  unfold layerBwd
  rw [M'.kernel_transfer]
  simp only [neg_neg] at h
  rw [h, show -(-θ + Δ) = θ - Δ by ring]
  ring

/-- The forward passage inverts the backward passage. -/
theorem layer_fwd_bwd (hF : LayerFit L a) (hF' : LayerFit L' (fun j => -a j))
    (hβ : L'.I.β = L.I.β) (hfac : L'.factor = L.factor) (Δ : ℝ) (hΔ : 0 < Δ)
    (ord : Space k) (p : ℝ) (χ : Space r) (hκ : (L.I.κ : ℝ) * |p| = p)
    (hκ' : (L'.I.κ : ℝ) * |-p| = -p) (θ v : ℝ)
    (h2 : layerArgsFrom L' (fun j => -a j) ord (-p) χ (-θ) v (-θ + Δ) ∈ M'.domain)
    (h1 : layerArgsFrom L a ord p χ (θ - Δ) (layerBwd L' M' a Δ ord p χ θ v) θ ∈ M.domain) :
    layerFwd L M a Δ ord p χ (θ - Δ) (layerBwd L' M' a Δ ord p χ θ v) = v := by
  set Wt := layerPassW L' M' (fun j => -a j) ord (-p) χ (-θ) v (-θ + Δ) with hWt
  have hWt_d := layerPassW_deriv L' M' (fun j => -a j) hF' ord (-p) χ hκ' (-θ) v (-θ + Δ)
    (by linarith) h2
  set W : ℝ → ℝ := fun ϑ => Wt (-ϑ) with hW
  have hWd : ∀ ϑ ∈ Icc (θ - Δ) θ, HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    intro ϑ hϑ
    have h0 := (hWt_d (-ϑ) ⟨by linarith [hϑ.2], by linarith [hϑ.1]⟩).comp ϑ (hasDerivAt_neg ϑ)
    have h : HasDerivAt W _ ϑ := h0
    rw [hβ, hfac, logTrajProfiles_neg, neg_neg] at h
    convert h using 1
    ring
  have hWl : W θ = v := by
    show Wt (-θ) = v
    rw [hWt]; exact layerPassW_left L' M' (fun j => -a j) ord (-p) χ (-θ) v (-θ + Δ) h2
  have hWr : W (θ - Δ) = layerBwd L' M' a Δ ord p χ θ v := by
    show Wt (-(θ - Δ)) = _
    rw [show -(θ - Δ) = -θ + Δ by ring, hWt,
      layerPassW_right L' M' (fun j => -a j) ord (-p) χ (-θ) v (-θ + Δ) (by linarith)]
    unfold layerBwd
    rw [M'.kernel_transfer]
    congr 2
    ring
  have hv' : ∀ ϑ ∈ Icc (θ - Δ) (θ - Δ + Δ), HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles a L.I.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
    rw [show θ - Δ + Δ = θ by ring]; exact hWd
  have hx1 : layerArgsFrom L a ord p χ (θ - Δ) (W (θ - Δ)) (θ - Δ + Δ) ∈ M.domain := by
    rw [hWr, show θ - Δ + Δ = θ by ring]; exact h1
  have h := layerFwd_exact L M a hF Δ hΔ ord p χ hκ W (θ - Δ) hv' hx1
  rw [hWr, show θ - Δ + Δ = θ by ring, hWl] at h
  exact h

#print axioms layer_transfer_flat
#print axioms layerPassW_deriv
#print axioms layerFwd_exact
#print axioms layerBwd_exact
#print axioms layer_fwd_bwd

end Hilbert16.TerminalAnnuli
