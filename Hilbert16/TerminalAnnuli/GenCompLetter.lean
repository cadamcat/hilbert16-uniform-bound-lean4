import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenCompArgs
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogRecovery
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

/-- The mismatch of a trimmed one-rate letter. -/
def gCompMismatch (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gCompOutput G i j T L aq L1 M1 L2 M2 Δ y -
    M.kernel.transfer (gCompArgs G i j T L aq L1 M1 Δ y)

/-- The presentation of a trimmed one-rate letter. -/
def gCompPresentation :
    TerminalPresentation (genParamCount G (k := k) (r := r) + 4)
      (1 + (nL + (nR + (1 + layerParDim k S0.card)))) where
  kernel := M.kernel
  arguments := explicitGraph (gCompBase G i j T L aq L1 M1 L2 M2 Δ M)
    (gCompBase_open G i j T L aq L1 M1 L2 M2 Δ M)
    (gCompArgs G i j T L aq L1 M1 Δ) (fun _ hy => gCompArgs_analytic hy.1)
  argument_admissible := fun _ hy => hy.2.1
  outputCoordinate := gCompOutput G i j T L aq L1 M1 L2 M2 Δ
  output_analytic := fun _ hy => gCompOutput_analytic hy.1
  physicalMismatch := gCompMismatch G i j T L aq L1 M1 L2 M2 Δ M
  mismatch_analytic := fun _ hy =>
    (gCompOutput_analytic hy.1).sub
      ((M.transfer_analytic _ hy.2.1).comp (gCompArgs_analytic hy.1))
  tied_identity := fun _ _ => rfl

/-- A trimmed one-rate letter, given its library and finite expression system. -/
def gCompLetter (hthr : 0 < M.thr) (lib : RetestablePrimitiveLibrary (.layer L.spec (M.certificate hthr)))
    (sys : TerminalLetterSystem (gCompPresentation G i j T L aq L1 M1 L2 M2 Δ M))
    (ord : Space a → Space k) (amp : Space a → ℝ) (χ : Space a → Space r) :
    TerminalLetter where
  parameterCount := genParamCount G (k := k) (r := r)
  argumentCount := 1 + (nL + (nR + (1 + layerParDim k S0.card)))
  parameter := genLayerParam G ord amp χ
  presentation := gCompPresentation G i j T L aq L1 M1 L2 M2 Δ M
  certificate := .primitive (.layer L.spec (M.certificate hthr)) lib M.stateRoom
  expressionSystem := sys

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

/-- Trimmed one-rate letters vanish along straightened trajectories. -/
theorem gComp_zero_on_path (hΔ : 0 < Δ)
    (hF : LayerFit L aq) (hF1 : LayerFit L1 aq) (hF2 : LayerFit L2 (fun j => -aq j))
    (hβ1 : L1.I.β = L.I.β) (hβ2 : L2.I.β = L.I.β)
    (hfac1 : L1.factor = L.factor) (hfac2 : L2.factor = L.factor)
    (y : Space (genParamCount G (k := k) (r := r) + 4))
    (ord : Space k) (χ : Space r) (θL vL θR vR p : ℝ)
    (hord : gord y = ord) (hchi : gchi y = χ)
    (hΘL : gΘL i y = θL) (hΥL : gΥL i y = vL) (hΘR : gΘR j y = θR) (hΥR : gΥR j y = vR)
    (hphat : gPhat G i T L aq y = p)
    (hκ : (L.I.κ : ℝ) * |p| = p) (hκ1 : (L1.I.κ : ℝ) * |p| = p)
    (hκ2 : (L2.I.κ : ℝ) * |-p| = -p)
    (W : ℝ → ℝ) (hWL : W θL = vL) (hWR : W θR = vR)
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * L.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles aq L.I.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hbase : y ∈ gCompBase G i j T L aq L1 M1 L2 M2 Δ M) :
    gCompMismatch G i j T L aq L1 M1 L2 M2 Δ M y = 0 := by
  obtain ⟨⟨_, hf, hb⟩, hdom, _⟩ := hbase
  have hsub : ∀ {u w : ℝ}, θL ≤ u → w ≤ θR → ∀ ϑ ∈ Icc u w, ϑ ∈ Icc θL θR :=
    fun hu hw ϑ hϑ => ⟨hu.trans hϑ.1, hϑ.2.trans hw⟩
  -- the forward trim
  have hcv1 : gcv1 G i T L aq L1 M1 Δ y = W (θL + Δ) := by
    have hx : layerArgsFrom L1 aq ord p χ θL (W θL) (θL + Δ) ∈ M1.domain := by
      have := hf
      simp only [mem_preimage, gFwdArgs, hord, hphat, hchi, hΘL, hΥL] at this
      rwa [hWL]
    have hv1 : ∀ ϑ ∈ Icc θL (θL + Δ), HasDerivAt W
        (p * L1.factor.realValue (Fin.append (Fin.append ord
          (logTrajProfiles aq L1.I.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ := by
      intro ϑ hϑ
      rw [hfac1, hβ1]
      have hle : θL + Δ ≤ θR := by
        have := layerArgsFrom_length_pos L1 M1 aq ord p χ θL (W θL) (θL + Δ) hx
        have h2 := layerArgsFrom_length_pos L M aq ord p χ (θL + Δ)
          (gcv1 G i T L aq L1 M1 Δ y) (θR - Δ) (by
            have := hdom
            simp only [mem_preimage, gCompArgs, hord, hphat, hchi, hΘL, hΘR] at this
            exact this)
        linarith
      exact hv ϑ (hsub le_rfl hle ϑ hϑ)
    have h := layerFwd_exact L1 M1 aq hF1 Δ hΔ ord p χ hκ1 W θL hv1 hx
    simp only [gcv1, hord, hphat, hchi, hΘL, hΥL]
    rw [← hWL]
    exact h
  have hmid : θL + Δ < θR - Δ := by
    have := hdom
    simp only [mem_preimage, gCompArgs, hord, hphat, hchi, hΘL, hΘR, hcv1] at this
    exact layerArgsFrom_length_pos L M aq ord p χ (θL + Δ) (W (θL + Δ)) (θR - Δ) this
  -- the backward trim
  have hcv2 : gcv2 G i j T L aq L2 M2 Δ y = W (θR - Δ) := by
    have hx : layerArgsFrom L2 (fun j => -aq j) ord (-p) χ (-θR) (W θR) (-θR + Δ) ∈
        M2.domain := by
      have := hb
      simp only [mem_preimage, gBwdArgs, hord, hphat, hchi, hΘR, hΥR] at this
      rwa [hWR]
    have hv2 : ∀ ϑ ∈ Icc (θR - Δ) θR, HasDerivAt W
        (p * L.factor.realValue (Fin.append (Fin.append ord
          (logTrajProfiles aq L.I.β χ ϑ (W ϑ))) (fun _ : Fin 1 => (0 : ℝ)))) ϑ :=
      fun ϑ hϑ => hv ϑ (hsub (by linarith) le_rfl ϑ hϑ)
    have h := layerBwd_exact L aq L2 M2 hF2 hβ2 hfac2 Δ hΔ ord p χ hκ2 W θR hv2 hx
    simp only [gcv2, hord, hphat, hchi, hΘR, hΥR]
    rw [← hWR]
    exact h
  -- the library kernel on the trimmed interval
  have hmain : M.solution (gCompArgs G i j T L aq L1 M1 Δ y) 1 =
      W (θR - Δ) - W (θL + Δ) - p * ((θR - Δ) - (θL + Δ)) := by
    have hx : layerArgsFrom L aq ord p χ (θL + Δ) (W (θL + Δ)) (θR - Δ) ∈ M.domain := by
      have := hdom
      simp only [mem_preimage, gCompArgs, hord, hphat, hchi, hΘL, hΘR, hcv1] at this
      exact this
    have h := layer_transfer_flat L M aq hF ord p χ hκ W (θL + Δ) (θR - Δ) hmid
      (fun ϑ hϑ => hv ϑ (hsub (by linarith) (by linarith) ϑ hϑ)) hx
    simp only [gCompArgs, hord, hphat, hchi, hΘL, hΘR, hcv1]
    exact h
  show gCompOutput G i j T L aq L1 M1 L2 M2 Δ y -
    M.kernel.transfer (gCompArgs G i j T L aq L1 M1 Δ y) = 0
  rw [M.kernel_transfer, hmain, gCompOutput, hcv1, hcv2, hphat, hΘL, hΘR]
  ring

#print axioms gCompPresentation
#print axioms gComp_zero_on_path

end Hilbert16.TerminalAnnuli
