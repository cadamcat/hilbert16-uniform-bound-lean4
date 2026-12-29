import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.LayerTrims
/-!
# Trimmed one-rate letters

The presentation pairs the one-rate library kernel on the trimmed interval
with the output displacement between the two bounded trims. Along a
straightened trajectory with admitted arguments all three passages are
exact, so the mismatch vanishes.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped Topology Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (L1 : LogLayerData nL nR S0.card r k) (M1 : LayerRoom L1.spec)
  (L2 : LogLayerData nR nL S0.card r k) (M2 : LayerRoom L2.spec) (Δ : ℝ)
variable (M : LayerRoom L.spec)

/-- Admitted one-rate arguments have positive clock length. -/
theorem layerArgsFrom_length_pos (L : LogLayerData nL nR S0.card r k) (M : LayerRoom L.spec)
    (aq : Fin r → ℚ) (ord : Space k) (p : ℝ) (χ : Space r) (θL vL θR : ℝ)
    (hx : layerArgsFrom L aq ord p χ θL vL θR ∈ M.domain) : θL < θR := by
  have h : M.thr < layerRate _ _ _ (layerArgsFrom L aq ord p χ θL vL θR) := hx.1
  rw [layerArgsFrom_rate] at h
  have hDa : (0 : ℝ) < L.Da := by exact_mod_cast L.Da_pos
  have hpos : 0 < (θR - θL) / (L.Da : ℝ) := lt_of_le_of_lt M.thr_nonneg h
  have := (div_pos_iff_of_pos_right hDa).mp hpos
  linarith

end Hilbert16.TerminalAnnuli
