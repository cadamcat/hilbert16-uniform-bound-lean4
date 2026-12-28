import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerPassages
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogRecovery
/-!
# One-rate letters vanish along straightened paths

For proposed ends whose letter values are clock-ordered straightened values,
whose slope equals the true amplitude ratio, and whose branch arguments are
admitted, the letter mismatch at those ends is zero: the one-rate transfer
equals the normalized straightened displacement of the path.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (M : LayerRoom L.spec)

section Extraction

variable (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
  (V : PolynomialVectorField) (e : Space 4)

@[simp] theorem geta_letter :
    geta (Fin.append (genLayerParam G ordF ampF chiF V) e) =
      Fin.snoc (α := fun _ => ℝ) (ordF (A.parameter V)) (ampF (A.parameter V)) := by
  simp [geta, genLayerParam]

@[simp] theorem gchi_letter :
    gchi (Fin.append (genLayerParam G ordF ampF chiF V) e) = chiF (A.parameter V) := by
  simp [gchi, genLayerParam]

theorem gord_letter :
    gord (Fin.append (genLayerParam G ordF ampF chiF V) e) = ordF (A.parameter V) := by
  funext l
  simp [gord]

end Extraction

/-- The branch arguments at letter ends are passage arguments. -/
theorem gBranch_eq_layerArgsFrom
    (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
    (V : PolynomialVectorField) (eL eR : Plane)
    (θL vL θR : ℝ) (p : ℝ)
    (hΘL : gΘL i (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = θL)
    (hΥL : gΥL i (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = vL)
    (hΘR : gΘR j (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = θR)
    (hphat : gPhat G i T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = p) :
    gBranch G i j T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) =
      layerArgsFrom L aq (ordF (A.parameter V)) p (chiF (A.parameter V))
        θL vL θR := by
  unfold gBranch
  rw [gord_letter, gchi_letter, hΘL, hΥL, hΘR, hphat]

/-- One-rate letters vanish along straightened paths. -/
theorem gMismatch_zero_on_path
    (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
    (V : PolynomialVectorField) (eL eR : Plane)
    (θL vL θR vR p : ℝ) (hL : θL < θR)
    (hΘL : gΘL i (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = θL)
    (hΥL : gΥL i (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = vL)
    (hΘR : gΘR j (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = θR)
    (hΥR : gΥR j (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = vR)
    (hphat : gPhat G i T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = p)
    (hκ : (L.I.κ : ℝ) * |p| = p)
    (wL_eq : ∀ i2, (L.wL i2 : ℝ) = (L.Da : ℝ) * |(aq (L.I.τ (.inl i2)) : ℝ)|)
    (wR_eq : ∀ i2, (L.wR i2 : ℝ) = (L.Da : ℝ) * |(aq (L.I.τ (.inr (.inl i2))) : ℝ)|)
    (hleft : ∀ i2, aq (L.I.τ (.inl i2)) < 0)
    (hright : ∀ i2, 0 < aq (L.I.τ (.inr (.inl i2))))
    (hslow : ∀ s, aq (L.I.τ (.inr (.inr s))) = 0)
    (W : ℝ → ℝ) (hWL : W θL = vL) (hWR : W θR = vR)
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append (ordF (A.parameter V))
        (logTrajProfiles aq L.I.β (chiF (A.parameter V)) θ (W θ)))
        (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) 1, L.factor.realValue (Fin.append (Fin.append
      (ordF (A.parameter V))
      (llProfilesR0 L.I t (W (θL + (θR - θL) * t) - W θL - p * (θR - θL) * t)
        (|p| * (θR - θL))
        (fun s => (chiF (A.parameter V)) (L.I.τ (.inr (.inr s))) *
          Real.exp ((aq (L.I.τ (.inr (.inr s))) : ℝ) * θL +
            ((L.I.β (L.I.τ (.inr (.inr s)))) : ℝ) * (W θL)))))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (hdom : gBranch G i j T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) ∈ M.domain) :
    gMismatch G i j T L aq M (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = 0 := by
  have hconn := gBranch_eq_layerArgsFrom G i j T L aq ordF ampF chiF V eL eR
    θL vL θR p hΘL hΥL hΘR hphat
  have hdom' : layerArgsFrom L aq (ordF (A.parameter V)) p (chiF (A.parameter V))
      θL (W θL) θR ∈ M.domain := by
    rw [hWL]
    exact hconn ▸ hdom
  have htr := layerArgsFrom_transfer L M aq (ordF (A.parameter V)) p
    (chiF (A.parameter V)) hκ wL_eq wR_eq
    hleft hright hslow W θL θR hL hv hΦ0 hdom'
  have hsol : M.solution (layerArgsFrom L aq (ordF (A.parameter V)) p
      (chiF (A.parameter V)) θL vL θR) 1 = vR - vL - p * (θR - θL) := by
    rw [← hWL, ← hWR]
    exact htr
  have hLen : gLen i j (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL eR)) = θR - θL := by
    unfold gLen
    rw [hΘR, hΘL]
  unfold gMismatch gOutput
  rw [M.kernel_transfer, hconn, hsol, hΥR, hΥL, hphat, hLen]
  ring

#print axioms gBranch_eq_layerArgsFrom
#print axioms gMismatch_zero_on_path

end Hilbert16.TerminalAnnuli
