import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenCompLetter
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedSubarc
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LayerTrims
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
/-!
# Mixed-trimmed one-rate letters over generalized atlases

For long subarcs of bounded clock-ratio length, the letter trims a fixed
clock length at both ends by large mixed rooms (forward from the left
endpoint, backward from the right endpoint, with a forward check), and runs
the one-rate library kernel on the clock interval between them. Along
straightened trajectories all passages are exact; the backward mixed trim
has nonzero state derivative, which gives the transverse regularity.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter Metric
open scoped Topology Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR mL mR oL oR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (D : LogSpecData mL mR r k) (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
  (Δ : ℝ) (LO : LogLayerData oL oR S0.card r k) (M : LayerRoom LO.spec)

/-- The forward mixed trim arguments. -/
def gOFwd (y : Space (genParamCount G (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y) (gΥL i y) (gΘL i y + Δ)

/-- The backward mixed trim arguments. -/
def gOBwd (y : Space (genParamCount G (k := k) (r := r) + 4)) : MixedPoint D.reverse.spec :=
  argsFrom D.reverse (gord y) (-gPhat G i T L aq y) (gchi y) (-gΘR j y) (gΥR j y)
    (-gΘR j y + Δ)

/-- The state after the left trim. -/
def gov1 (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  fwdPass D M1 Δ (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y) (gΥL i y)

/-- The state before the right trim. -/
def gov2 (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  bwdPass D M2 Δ (gord y) (gPhat G i T L aq y) (gchi y) (gΘR j y) (gΥR j y)

/-- The forward check from the backward end. -/
def gOCheck (y : Space (genParamCount G (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (gord y) (gPhat G i T L aq y) (gchi y) (gΘR j y - Δ)
    (gov2 G i j T L aq D M2 Δ y) (gΘR j y)

/-- The one-rate library kernel arguments on the trimmed interval. -/
def gOMain (y : Space (genParamCount G (k := k) (r := r) + 4)) : LayerPoint LO.spec :=
  layerArgsFrom LO aq (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y + Δ)
    (gov1 G i T L aq D M1 Δ y) (gΘR j y - Δ)

/-- The output displacement. -/
def gOOutput (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gov2 G i j T L aq D M2 Δ y - gov1 G i T L aq D M1 Δ y -
    gPhat G i T L aq y * ((gΘR j y - Δ) - (gΘL i y + Δ))

/-- Both trims admitted. -/
def gOPass : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gUBase G i j T L aq ∩ (gOFwd G i T L aq D Δ ⁻¹' M1.domain ∩
    gOBwd G i j T L aq D Δ ⁻¹' M2.domain)

section Analytic

variable {G i j T L aq D M1 M2 Δ LO M}

theorem gPhatU {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gUBase G i j T L aq) : AnalyticAt ℝ (gPhat G i T L aq) y :=
  gPhat_analytic G i j T L aq hy.1.1 (gPsiBall_sub T hy.1.2) hy.2

theorem gOFwd_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gUBase G i j T L aq) : AnalyticAt ℝ (gOFwd G i T L aq D Δ) y :=
  argsFrom_analytic D (gord_analytic y) (gPhatU hy) (gchi_analytic y)
    (gΘL_analytic i j hy.1.1) (gΥL_analytic i j hy.1.1)
    ((gΘL_analytic i j hy.1.1).add analyticAt_const)

theorem gOBwd_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gUBase G i j T L aq) : AnalyticAt ℝ (gOBwd G i j T L aq D Δ) y :=
  argsFrom_analytic D.reverse (gord_analytic y) (gPhatU hy).neg (gchi_analytic y)
    (gΘR_analytic i j hy.1.1).neg (gΥR_analytic i j hy.1.1)
    ((gΘR_analytic i j hy.1.1).neg.add analyticAt_const)

theorem gov1_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gOPass G i j T L aq D M1 M2 Δ) : AnalyticAt ℝ (gov1 G i T L aq D M1 Δ) y := by
  have h := (M1.transfer_analytic _ hy.2.1).comp (gOFwd_analytic (D := D) (Δ := Δ) hy.1)
  exact ((gΥL_analytic i j hy.1.1.1).add ((gPhatU hy.1).mul analyticAt_const)).add h

theorem gov2_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gOPass G i j T L aq D M1 M2 Δ) :
    AnalyticAt ℝ (gov2 G i j T L aq D M2 Δ) y := by
  have h := (M2.transfer_analytic _ hy.2.2).comp (gOBwd_analytic (D := D) (Δ := Δ) hy.1)
  exact ((gΥR_analytic i j hy.1.1.1).add ((gPhatU hy.1).neg.mul analyticAt_const)).add h

theorem gOPass_open : IsOpen (gOPass G i j T L aq D M1 M2 Δ) := by
  have hc1 : ContinuousOn (gOFwd G i T L aq D Δ) (gUBase G i j T L aq) := fun y hy =>
    (gOFwd_analytic hy).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (gOBwd G i j T L aq D Δ) (gUBase G i j T L aq) := fun y hy =>
    (gOBwd_analytic hy).continuousAt.continuousWithinAt
  have h1 := hc1.isOpen_inter_preimage (gUBase_open G i j T L aq)
    (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope)
  have h2 := hc2.isOpen_inter_preimage (gUBase_open G i j T L aq)
    (undampedMixedDomain_open D.reverse.spec M2.amp M2.inRad M2.pSlack M2.maxSlope)
  have : gOPass G i j T L aq D M1 M2 Δ =
      (gUBase G i j T L aq ∩ gOFwd G i T L aq D Δ ⁻¹' M1.domain) ∩
        (gUBase G i j T L aq ∩ gOBwd G i j T L aq D Δ ⁻¹' M2.domain) := by
    ext y; simp only [gOPass, mem_inter_iff, mem_preimage]; tauto
  rw [this]
  exact h1.inter h2

theorem gOMain_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gOPass G i j T L aq D M1 M2 Δ) :
    AnalyticAt ℝ (gOMain G i j T L aq D M1 Δ LO) y :=
  layerArgsFrom_analytic LO aq (gord_analytic y) (gPhatU hy.1) (gchi_analytic y)
    ((gΘL_analytic i j hy.1.1.1).add analyticAt_const) (gov1_analytic hy)
    ((gΘR_analytic i j hy.1.1.1).sub analyticAt_const)

theorem gOCheck_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gOPass G i j T L aq D M1 M2 Δ) :
    AnalyticAt ℝ (gOCheck G i j T L aq D M2 Δ) y :=
  argsFrom_analytic D (gord_analytic y) (gPhatU hy.1) (gchi_analytic y)
    ((gΘR_analytic i j hy.1.1.1).sub analyticAt_const) (gov2_analytic hy)
    (gΘR_analytic i j hy.1.1.1)

theorem gOOutput_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gOPass G i j T L aq D M1 M2 Δ) :
    AnalyticAt ℝ (gOOutput G i j T L aq D M1 M2 Δ) y :=
  ((gov2_analytic hy).sub (gov1_analytic hy)).sub ((gPhatU hy.1).mul
    (((gΘR_analytic i j hy.1.1.1).sub analyticAt_const).sub
      ((gΘL_analytic i j hy.1.1.1).add analyticAt_const)))

end Analytic

/-- The admitted base. -/
def gOBase : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gOPass G i j T L aq D M1 M2 Δ ∩ (gOMain G i j T L aq D M1 Δ LO ⁻¹' M.domain ∩
    gOCheck G i j T L aq D M2 Δ ⁻¹' M1.domain)

theorem gOBase_open : IsOpen (gOBase G i j T L aq D M1 M2 Δ LO M) := by
  have hc : ContinuousOn (gOMain G i j T L aq D M1 Δ LO) (gOPass G i j T L aq D M1 M2 Δ) :=
    fun y hy => (gOMain_analytic hy).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (gOCheck G i j T L aq D M2 Δ) (gOPass G i j T L aq D M1 M2 Δ) :=
    fun y hy => (gOCheck_analytic hy).continuousAt.continuousWithinAt
  have h1 := hc.isOpen_inter_preimage gOPass_open M.domain_open
  have h2 := hc'.isOpen_inter_preimage gOPass_open
    (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope)
  have : gOBase G i j T L aq D M1 M2 Δ LO M =
      (gOPass G i j T L aq D M1 M2 Δ ∩ gOMain G i j T L aq D M1 Δ LO ⁻¹' M.domain) ∩
        (gOPass G i j T L aq D M1 M2 Δ ∩ gOCheck G i j T L aq D M2 Δ ⁻¹' M1.domain) := by
    ext y; simp only [gOBase, mem_inter_iff, mem_preimage]; tauto
  rw [this]
  exact h1.inter h2

/-- The mismatch. -/
def gOMismatch (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gOOutput G i j T L aq D M1 M2 Δ y - M.kernel.transfer (gOMain G i j T L aq D M1 Δ LO y)

/-- The presentation. -/
def gOPresentation :
    TerminalPresentation (genParamCount G (k := k) (r := r) + 4)
      (1 + (oL + (oR + (1 + layerParDim k S0.card)))) where
  kernel := M.kernel
  arguments := explicitGraph (gOBase G i j T L aq D M1 M2 Δ LO M)
    (gOBase_open G i j T L aq D M1 M2 Δ LO M)
    (gOMain G i j T L aq D M1 Δ LO) (fun _ hy => gOMain_analytic hy.1)
  argument_admissible := fun _ hy => hy.2.1
  outputCoordinate := gOOutput G i j T L aq D M1 M2 Δ
  output_analytic := fun _ hy => gOOutput_analytic hy.1
  physicalMismatch := gOMismatch G i j T L aq D M1 M2 Δ LO M
  mismatch_analytic := fun _ hy =>
    (gOOutput_analytic hy.1).sub ((M.transfer_analytic _ hy.2.1).comp (gOMain_analytic hy.1))
  tied_identity := fun _ _ => rfl

/-- The letter, given its library and finite expression system. -/
def gOLetter (hthr : 0 < M.thr) (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hthr)))
    (sys : TerminalLetterSystem (gOPresentation G i j T L aq D M1 M2 Δ LO M))
    (ord : Space a → Space k) (amp : Space a → ℝ) (χ : Space a → Space r) : TerminalLetter where
  parameterCount := genParamCount G (k := k) (r := r)
  argumentCount := 1 + (oL + (oR + (1 + layerParDim k S0.card)))
  parameter := genLayerParam G ord amp χ
  presentation := gOPresentation G i j T L aq D M1 M2 Δ LO M
  certificate := .primitive (.layer LO.spec (M.certificate hthr)) lib M.stateRoom
  expressionSystem := sys

/-- The letters vanish along straightened trajectories. -/
theorem gO_zero_on_path (hΔ : 0 < Δ) (hF : LayerFit LO aq)
    (y : Space (genParamCount G (k := k) (r := r) + 4))
    (ord : Space k) (χ : Space r) (θL vL θR vR p : ℝ)
    (hord : gord y = ord) (hchi : gchi y = χ)
    (hΘL : gΘL i y = θL) (hΥL : gΥL i y = vL) (hΘR : gΘR j y = θR) (hΥR : gΥR j y = vR)
    (hphat : gPhat G i T L aq y = p)
    (hκ : (D.κ : ℝ) * |p| = p) (hκ' : (D.κ : ℝ) * p = |p|)
    (hκO : (LO.I.κ : ℝ) * |p| = p)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (W : ℝ → ℝ) (hWL : W θL = vL) (hWR : W θR = vR)
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hvO : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * LO.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles aq LO.I.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hbase : y ∈ gOBase G i j T L aq D M1 M2 Δ LO M) :
    gOMismatch G i j T L aq D M1 M2 Δ LO M y = 0 := by
  obtain ⟨⟨_, hf, hb⟩, hdom, _⟩ := hbase
  have hsub : ∀ {u w : ℝ}, θL ≤ u → w ≤ θR → ∀ ϑ ∈ Icc u w, ϑ ∈ Icc θL θR :=
    fun hu hw ϑ hϑ => ⟨hu.trans hϑ.1, hϑ.2.trans hw⟩
  have hmid : θL + Δ < θR - Δ := by
    have := hdom
    simp only [mem_preimage, gOMain, hΘL, hΘR] at this
    exact layerArgsFrom_length_pos LO M aq _ _ _ _ _ _ this
  have hcv1 : gov1 G i T L aq D M1 Δ y = W (θL + Δ) := by
    have hx : argsFrom D ord p χ θL (W θL) (θL + Δ) ∈ M1.domain := by
      have := hf
      simp only [mem_preimage, gOFwd, hord, hphat, hchi, hΘL, hΥL] at this
      rwa [hWL]
    have h := fwdPass_exact D M1 Δ hΔ ord p hκ hκ' χ hnorm W θL
      (fun ϑ hϑ => hv ϑ (hsub le_rfl (by linarith) ϑ hϑ)) hx
    simp only [gov1, hord, hphat, hchi, hΘL, hΥL]
    rw [← hWL]
    exact h
  have hcv2 : gov2 G i j T L aq D M2 Δ y = W (θR - Δ) := by
    have hx : argsFrom D.reverse ord (-p) χ (-θR) (W θR) (-θR + Δ) ∈ M2.domain := by
      have := hb
      simp only [mem_preimage, gOBwd, hord, hphat, hchi, hΘR, hΥR] at this
      rwa [hWR]
    have h := bwdPass_exact D M2 Δ hΔ ord p hκ hκ' χ hnorm W θR
      (fun ϑ hϑ => hv ϑ (hsub (by linarith) le_rfl ϑ hϑ)) hx
    simp only [gov2, hord, hphat, hchi, hΘR, hΥR]
    rw [← hWR]
    exact h
  have hmain : M.solution (gOMain G i j T L aq D M1 Δ LO y) 1 =
      W (θR - Δ) - W (θL + Δ) - p * ((θR - Δ) - (θL + Δ)) := by
    have hx : layerArgsFrom LO aq ord p χ (θL + Δ) (W (θL + Δ)) (θR - Δ) ∈ M.domain := by
      have := hdom
      simp only [mem_preimage, gOMain, hord, hphat, hchi, hΘL, hΘR, hcv1] at this
      exact this
    have h := layer_transfer_flat LO M aq hF ord p χ hκO W (θL + Δ) (θR - Δ) hmid
      (fun ϑ hϑ => hvO ϑ (hsub (by linarith) (by linarith) ϑ hϑ)) hx
    simp only [gOMain, hord, hphat, hchi, hΘL, hΘR, hcv1]
    exact h
  show gOOutput G i j T L aq D M1 M2 Δ y -
    M.kernel.transfer (gOMain G i j T L aq D M1 Δ LO y) = 0
  rw [M.kernel_transfer, hmain, gOOutput, hcv1, hcv2, hphat, hΘL, hΘR]
  ring

#print axioms gOPresentation
#print axioms gO_zero_on_path

end Hilbert16.TerminalAnnuli
