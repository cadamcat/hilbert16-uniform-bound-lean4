import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.CompLetter
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
/-!
# Trimmed mixed letters over generalized atlases

The presentation pairs the mixed library kernel on the trimmed interval with
the output displacement between the two trims of fixed clock-ratio length.
Along a straightened trajectory with admitted arguments all three passages
are exact, so the mismatch vanishes.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric
open scoped Topology Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR mL mR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (D : LogSpecData mL mR r k) (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
  (ΔW κ : ℝ) (M : MixedRoom D.spec) (Tmax : ℝ)

/-- The mismatch of a trimmed mixed letter. -/
def gMMismatch (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gMOutput G i j T L aq D M1 M2 ΔW κ y - M.kernel.transfer (gMCompArgs G i j T L aq D M1 ΔW κ y)

/-- The presentation of a trimmed mixed letter. -/
def gMPresentation :
    TerminalPresentation (genParamCount G (k := k) (r := r) + 4)
      (1 + (1 + (mL + (mR + (1 + (k + 1)))))) where
  kernel := M.kernel
  arguments := explicitGraph (gMBase G i j T L aq D M1 M2 ΔW κ M Tmax)
    (gMBase_open G i j T L aq D M1 M2 ΔW κ M Tmax)
    (gMCompArgs G i j T L aq D M1 ΔW κ) (fun _ hy => gMCompArgs_analytic hy.1)
  argument_admissible := fun _ hy => hy.2.1
  outputCoordinate := gMOutput G i j T L aq D M1 M2 ΔW κ
  output_analytic := fun _ hy => gMOutput_analytic hy.1
  physicalMismatch := gMMismatch G i j T L aq D M1 M2 ΔW κ M
  mismatch_analytic := fun _ hy =>
    (gMOutput_analytic hy.1).sub
      ((M.transfer_analytic _ hy.2.1).comp (gMCompArgs_analytic hy.1))
  tied_identity := fun _ _ => rfl

/-- A trimmed mixed letter, given its library and finite expression system. -/
def gMLetter (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (sys : TerminalLetterSystem (gMPresentation G i j T L aq D M1 M2 ΔW κ M Tmax))
    (ord : Space a → Space k) (amp : Space a → ℝ) (χ : Space a → Space r) :
    TerminalLetter where
  parameterCount := genParamCount G (k := k) (r := r)
  argumentCount := 1 + (1 + (mL + (mR + (1 + (k + 1)))))
  parameter := genLayerParam G ord amp χ
  presentation := gMPresentation G i j T L aq D M1 M2 ΔW κ M Tmax
  certificate := .primitive (.mixed D.spec (M.certificate rfl)) lib M.stateRoom
  expressionSystem := sys

/-- Trimmed mixed letters vanish along straightened trajectories. -/
theorem gM_zero_on_path (hΔW : 0 < ΔW)
    (y : Space (genParamCount G (k := k) (r := r) + 4))
    (ord : Space k) (χ : Space r) (θL vL θR vR p : ℝ)
    (hord : gord y = ord) (hchi : gchi y = χ)
    (hΘL : gΘL i y = θL) (hΥL : gΥL i y = vL) (hΘR : gΘR j y = θR) (hΥR : gΥR j y = vR)
    (hphat : gPhat G i T L aq y = p)
    (hκ : (D.κ : ℝ) * |p| = p) (hκ' : (D.κ : ℝ) * p = |p|)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (W : ℝ → ℝ) (hWL : W θL = vL) (hWR : W θR = vR)
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hbase : y ∈ gMBase G i j T L aq D M1 M2 ΔW κ M Tmax) :
    gMMismatch G i j T L aq D M1 M2 ΔW κ M y = 0 := by
  obtain ⟨⟨hslope, hf, hb⟩, hdom, _⟩ := hbase
  set Δ := gTrim G i T L aq ΔW κ y with hΔdef
  have hΔ : 0 < Δ := by
    have h2 : 0 < κ * gPhat G i T L aq y := hslope.2
    exact div_pos hΔW h2
  have hsub : ∀ {u w : ℝ}, θL ≤ u → w ≤ θR → ∀ ϑ ∈ Icc u w, ϑ ∈ Icc θL θR :=
    fun hu hw ϑ hϑ => ⟨hu.trans hϑ.1, hϑ.2.trans hw⟩
  have hmid0 : θL + Δ < θR - Δ := by
    have h := (undampedMixedDomain_facts D.spec M.amp M.inRad M.pSlack M.maxSlope _ hdom).1
    simp only [gMCompArgs, argsFrom_length] at h
    rw [hΘL, hΘR] at h
    linarith
  -- the forward trim
  have hcv1 : gmv1 G i T L aq D M1 ΔW κ y = W (θL + Δ) := by
    have hx : argsFrom D ord p χ θL (W θL) (θL + Δ) ∈ M1.domain := by
      have := hf
      simp only [mem_preimage, gMFwdArgs, hord, hphat, hchi, hΘL, hΥL] at this
      rwa [hWL]
    have h := fwdPass_exact D M1 Δ hΔ ord p hκ hκ' χ hnorm W θL
      (fun ϑ hϑ => hv ϑ (hsub le_rfl (by linarith) ϑ hϑ)) hx
    simp only [gmv1, hord, hphat, hchi, hΘL, hΥL]
    rw [← hWL]
    exact h
  -- the backward trim
  have hcv2 : gmv2 G i j T L aq D M2 ΔW κ y = W (θR - Δ) := by
    have hx : argsFrom D.reverse ord (-p) χ (-θR) (W θR) (-θR + Δ) ∈ M2.domain := by
      have := hb
      simp only [mem_preimage, gMBwdArgs, hord, hphat, hchi, hΘR, hΥR] at this
      rwa [hWR]
    have h := bwdPass_exact D M2 Δ hΔ ord p hκ hκ' χ hnorm W θR
      (fun ϑ hϑ => hv ϑ (hsub (by linarith) le_rfl ϑ hϑ)) hx
    simp only [gmv2, hord, hphat, hchi, hΘR, hΥR]
    rw [← hWR]
    exact h
  -- the library kernel on the trimmed interval
  have hmain : M.solution (gMCompArgs G i j T L aq D M1 ΔW κ y) 1 =
      W (θR - Δ) - W (θL + Δ) - p * ((θR - Δ) - (θL + Δ)) := by
    have hx : argsFrom D ord p χ (θL + Δ) (W (θL + Δ)) (θR - Δ) ∈ M.domain := by
      have := hdom
      simp only [mem_preimage, gMCompArgs, hord, hphat, hchi, hΘL, hΘR, hcv1] at this
      exact this
    have h := argsFrom_transfer D M ord p hκ hκ' χ W (θL + Δ) (θR - Δ) hmid0
      (fun ϑ hϑ => hv ϑ (hsub (by linarith) (by linarith) ϑ hϑ)) hnorm hx
    simp only [gMCompArgs, hord, hphat, hchi, hΘL, hΘR, hcv1]
    exact h
  show gMOutput G i j T L aq D M1 M2 ΔW κ y -
    M.kernel.transfer (gMCompArgs G i j T L aq D M1 ΔW κ y) = 0
  rw [M.kernel_transfer, hmain, gMOutput, hcv1, hcv2, hphat, hΘL, hΘR]
  ring

#print axioms gMPresentation
#print axioms gM_zero_on_path

end Hilbert16.TerminalAnnuli
