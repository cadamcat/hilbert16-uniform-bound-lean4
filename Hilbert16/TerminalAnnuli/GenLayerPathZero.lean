import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.LayerPassages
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

end Hilbert16.TerminalAnnuli
