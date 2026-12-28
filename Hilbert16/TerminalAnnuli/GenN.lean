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
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenOLetter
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
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
/-!
# Chained mixed letters over generalized atlases

For long subarcs of large clock-ratio length at any small slope, the letter
trims a fixed clock length at both ends by large mixed rooms (forward from
the left endpoint, backward from the right endpoint with a forward check),
then runs from the left: a one-rate library passage of fixed clock-ratio
length `Δ_W` (clock length `Δ_W / (κ p̂)`), the mixed library kernel up to
clock-ratio length `Δ_W` before the right trim, and finally the one-rate
library kernel of the letter on that last stretch. All passages of
unbounded clock length are library passages; the large rooms only see the
fixed clock length of the trims.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter Metric
open scoped Topology Real

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR mL mR uL uR oL oR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (D : LogSpecData mL mR r k) (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
  (Δ : ℝ) (LU : LogLayerData uL uR S0.card r k) (MU : LayerRoom LU.spec)
  (M : MixedRoom D.spec) (LO : LogLayerData oL oR S0.card r k) (MO : LayerRoom LO.spec)
  (ΔW κ : ℝ)

/-- The left one-rate passage arguments after the left trim. -/
def gNLArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) : LayerPoint LU.spec :=
  layerArgsFrom LU aq (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y + Δ)
    (gov1 G i T L aq D M1 Δ y) (gΘL i y + Δ + gTrim G i T L aq ΔW κ y)

/-- The state after the left one-rate passage. -/
def gnv3 (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gov1 G i T L aq D M1 Δ y + gPhat G i T L aq y * gTrim G i T L aq ΔW κ y +
    MU.kernel.transfer (gNLArgs G i T L aq D M1 Δ LU ΔW κ y)

/-- The middle mixed library arguments. -/
def gNMArgs (y : Space (genParamCount G (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y + Δ + gTrim G i T L aq ΔW κ y)
    (gnv3 G i T L aq D M1 Δ LU MU ΔW κ y) (gΘR j y - Δ - gTrim G i T L aq ΔW κ y)

/-- The state after the middle mixed passage. -/
def gnv4 (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gnv3 G i T L aq D M1 Δ LU MU ΔW κ y + gPhat G i T L aq y *
    ((gΘR j y - Δ - gTrim G i T L aq ΔW κ y) - (gΘL i y + Δ + gTrim G i T L aq ΔW κ y)) +
    M.kernel.transfer (gNMArgs G i j T L aq D M1 Δ LU MU ΔW κ y)

/-- The one-rate kernel arguments of the last stretch. -/
def gNMain (y : Space (genParamCount G (k := k) (r := r) + 4)) : LayerPoint LO.spec :=
  layerArgsFrom LO aq (gord y) (gPhat G i T L aq y) (gchi y)
    (gΘR j y - Δ - gTrim G i T L aq ΔW κ y) (gnv4 G i j T L aq D M1 Δ LU MU M ΔW κ y)
    (gΘR j y - Δ)

/-- The output displacement. -/
def gNOutput (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gov2 G i j T L aq D M2 Δ y - gnv4 G i j T L aq D M1 Δ LU MU M ΔW κ y -
    gPhat G i T L aq y * gTrim G i T L aq ΔW κ y

/-- The mismatch. -/
def gNMismatch (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gNOutput G i j T L aq D M1 M2 Δ LU MU M ΔW κ y -
    MO.kernel.transfer (gNMain G i j T L aq D M1 Δ LU MU M LO ΔW κ y)

/-- Slope of the prescribed sign and both trims admitted. -/
def gNPass : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gMSlopeBase G i j T L aq κ ∩ (gOFwd G i T L aq D Δ ⁻¹' M1.domain ∩
    gOBwd G i j T L aq D Δ ⁻¹' M2.domain)

/-- The left one-rate passage admitted. -/
def gNPass2 : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gNPass G i j T L aq D M1 M2 Δ κ ∩ gNLArgs G i T L aq D M1 Δ LU ΔW κ ⁻¹' MU.domain

/-- The middle mixed passage admitted. -/
def gNPass3 : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gNPass2 G i j T L aq D M1 M2 Δ LU MU ΔW κ ∩ gNMArgs G i j T L aq D M1 Δ LU MU ΔW κ ⁻¹' M.domain

/-- The admitted base. -/
def gNBase : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gNPass3 G i j T L aq D M1 M2 Δ LU MU M ΔW κ ∩
    (gNMain G i j T L aq D M1 Δ LU MU M LO ΔW κ ⁻¹' MO.domain ∩
      gOCheck G i j T L aq D M2 Δ ⁻¹' M1.domain)

section Analytic

variable {G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ}

theorem gNPass_opass {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gNPass G i j T L aq D M1 M2 Δ κ) : y ∈ gOPass G i j T L aq D M1 M2 Δ :=
  ⟨hy.1.1, hy.2⟩

theorem gNLArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gNPass G i j T L aq D M1 M2 Δ κ) :
    AnalyticAt ℝ (gNLArgs G i T L aq D M1 Δ LU ΔW κ) y :=
  layerArgsFrom_analytic LU aq (gord_analytic y) (gPhat_an hy.1) (gchi_analytic y)
    ((gΘL_analytic i j hy.1.1.1.1).add analyticAt_const) (gov1_analytic (gNPass_opass hy))
    (((gΘL_analytic i j hy.1.1.1.1).add analyticAt_const).add (gTrim_analytic hy.1))

theorem gnv3_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gNPass2 G i j T L aq D M1 M2 Δ LU MU ΔW κ) :
    AnalyticAt ℝ (gnv3 G i T L aq D M1 Δ LU MU ΔW κ) y :=
  ((gov1_analytic (gNPass_opass hy.1)).add ((gPhat_an hy.1.1).mul (gTrim_analytic hy.1.1))).add
    ((MU.transfer_analytic _ hy.2).comp (gNLArgs_analytic hy.1))

theorem gNMArgs_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gNPass2 G i j T L aq D M1 M2 Δ LU MU ΔW κ) :
    AnalyticAt ℝ (gNMArgs G i j T L aq D M1 Δ LU MU ΔW κ) y :=
  argsFrom_analytic D (gord_analytic y) (gPhat_an hy.1.1) (gchi_analytic y)
    (((gΘL_analytic i j hy.1.1.1.1.1).add analyticAt_const).add (gTrim_analytic hy.1.1))
    (gnv3_analytic hy)
    (((gΘR_analytic i j hy.1.1.1.1.1).sub analyticAt_const).sub (gTrim_analytic hy.1.1))

theorem gnv4_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gNPass3 G i j T L aq D M1 M2 Δ LU MU M ΔW κ) :
    AnalyticAt ℝ (gnv4 G i j T L aq D M1 Δ LU MU M ΔW κ) y :=
  ((gnv3_analytic hy.1).add ((gPhat_an hy.1.1.1).mul
    ((((gΘR_analytic i j hy.1.1.1.1.1.1).sub analyticAt_const).sub (gTrim_analytic hy.1.1.1)).sub
      (((gΘL_analytic i j hy.1.1.1.1.1.1).add analyticAt_const).add (gTrim_analytic hy.1.1.1))))).add
    ((M.transfer_analytic _ hy.2).comp (gNMArgs_analytic hy.1))

theorem gNMain_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gNPass3 G i j T L aq D M1 M2 Δ LU MU M ΔW κ) :
    AnalyticAt ℝ (gNMain G i j T L aq D M1 Δ LU MU M LO ΔW κ) y :=
  layerArgsFrom_analytic LO aq (gord_analytic y) (gPhat_an hy.1.1.1) (gchi_analytic y)
    (((gΘR_analytic i j hy.1.1.1.1.1.1).sub analyticAt_const).sub (gTrim_analytic hy.1.1.1))
    (gnv4_analytic hy) ((gΘR_analytic i j hy.1.1.1.1.1.1).sub analyticAt_const)

theorem gNOutput_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gNPass3 G i j T L aq D M1 M2 Δ LU MU M ΔW κ) :
    AnalyticAt ℝ (gNOutput G i j T L aq D M1 M2 Δ LU MU M ΔW κ) y :=
  ((gov2_analytic (gNPass_opass hy.1.1)).sub (gnv4_analytic hy)).sub
    ((gPhat_an hy.1.1.1).mul (gTrim_analytic hy.1.1.1))

theorem gNPass_open : IsOpen (gNPass G i j T L aq D M1 M2 Δ κ) := by
  have hc1 : ContinuousOn (gOFwd G i T L aq D Δ) (gMSlopeBase G i j T L aq κ) := fun y hy =>
    (gOFwd_analytic hy.1).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn (gOBwd G i j T L aq D Δ) (gMSlopeBase G i j T L aq κ) := fun y hy =>
    (gOBwd_analytic hy.1).continuousAt.continuousWithinAt
  have h1 := hc1.isOpen_inter_preimage gMSlopeBase_open
    (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope)
  have h2 := hc2.isOpen_inter_preimage gMSlopeBase_open
    (undampedMixedDomain_open D.reverse.spec M2.amp M2.inRad M2.pSlack M2.maxSlope)
  have : gNPass G i j T L aq D M1 M2 Δ κ =
      (gMSlopeBase G i j T L aq κ ∩ gOFwd G i T L aq D Δ ⁻¹' M1.domain) ∩
        (gMSlopeBase G i j T L aq κ ∩ gOBwd G i j T L aq D Δ ⁻¹' M2.domain) := by
    ext y; simp only [gNPass, mem_inter_iff, mem_preimage]; tauto
  rw [this]
  exact h1.inter h2

theorem gNPass2_open : IsOpen (gNPass2 G i j T L aq D M1 M2 Δ LU MU ΔW κ) := by
  have hc : ContinuousOn (gNLArgs G i T L aq D M1 Δ LU ΔW κ) (gNPass G i j T L aq D M1 M2 Δ κ) :=
    fun y hy => (gNLArgs_analytic hy).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage gNPass_open MU.domain_open

theorem gNPass3_open : IsOpen (gNPass3 G i j T L aq D M1 M2 Δ LU MU M ΔW κ) := by
  have hc : ContinuousOn (gNMArgs G i j T L aq D M1 Δ LU MU ΔW κ)
      (gNPass2 G i j T L aq D M1 M2 Δ LU MU ΔW κ) :=
    fun y hy => (gNMArgs_analytic hy).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage gNPass2_open
    (undampedMixedDomain_open D.spec M.amp M.inRad M.pSlack M.maxSlope)

theorem gNBase_open : IsOpen (gNBase G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ) := by
  have hc : ContinuousOn (gNMain G i j T L aq D M1 Δ LU MU M LO ΔW κ)
      (gNPass3 G i j T L aq D M1 M2 Δ LU MU M ΔW κ) :=
    fun y hy => (gNMain_analytic hy).continuousAt.continuousWithinAt
  have hc' : ContinuousOn (gOCheck G i j T L aq D M2 Δ)
      (gNPass3 G i j T L aq D M1 M2 Δ LU MU M ΔW κ) :=
    fun y hy => (gOCheck_analytic (gNPass_opass hy.1.1)).continuousAt.continuousWithinAt
  have h1 := hc.isOpen_inter_preimage gNPass3_open MO.domain_open
  have h2 := hc'.isOpen_inter_preimage gNPass3_open
    (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope)
  have : gNBase G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ =
      (gNPass3 G i j T L aq D M1 M2 Δ LU MU M ΔW κ ∩
        gNMain G i j T L aq D M1 Δ LU MU M LO ΔW κ ⁻¹' MO.domain) ∩
      (gNPass3 G i j T L aq D M1 M2 Δ LU MU M ΔW κ ∩ gOCheck G i j T L aq D M2 Δ ⁻¹' M1.domain) := by
    ext y; simp only [gNBase, mem_inter_iff, mem_preimage]; tauto
  rw [this]
  exact h1.inter h2

end Analytic

/-- The presentation of a chained mixed letter. -/
def gNPresentation :
    TerminalPresentation (genParamCount G (k := k) (r := r) + 4)
      (1 + (oL + (oR + (1 + layerParDim k S0.card)))) where
  kernel := MO.kernel
  arguments := explicitGraph (gNBase G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ)
    gNBase_open (gNMain G i j T L aq D M1 Δ LU MU M LO ΔW κ) (fun _ hy => gNMain_analytic hy.1)
  argument_admissible := fun _ hy => hy.2.1
  outputCoordinate := gNOutput G i j T L aq D M1 M2 Δ LU MU M ΔW κ
  output_analytic := fun _ hy => gNOutput_analytic hy.1
  physicalMismatch := gNMismatch G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ
  mismatch_analytic := fun _ hy =>
    (gNOutput_analytic hy.1).sub ((MO.transfer_analytic _ hy.2.1).comp (gNMain_analytic hy.1))
  tied_identity := fun _ _ => rfl

/-- The letter, given its library and finite expression system. -/
def gNLetter (hthr : 0 < MO.thr)
    (lib : RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthr)))
    (sys : TerminalLetterSystem (gNPresentation G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ))
    (ord : Space a → Space k) (amp : Space a → ℝ) (χ : Space a → Space r) : TerminalLetter where
  parameterCount := genParamCount G (k := k) (r := r)
  argumentCount := 1 + (oL + (oR + (1 + layerParDim k S0.card)))
  parameter := genLayerParam G ord amp χ
  presentation := gNPresentation G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ
  certificate := .primitive (.layer LO.spec (MO.certificate hthr)) lib MO.stateRoom
  expressionSystem := sys

/-- The letters vanish along straightened trajectories. -/
theorem gN_zero_on_path (hΔ : 0 < Δ) (hΔW : 0 < ΔW) (hFU : LayerFit LU aq) (hFO : LayerFit LO aq)
    (y : Space (genParamCount G (k := k) (r := r) + 4))
    (ord : Space k) (χ : Space r) (θL vL θR vR p : ℝ)
    (hord : gord y = ord) (hchi : gchi y = χ)
    (hΘL : gΘL i y = θL) (hΥL : gΥL i y = vL) (hΘR : gΘR j y = θR) (hΥR : gΥR j y = vR)
    (hphat : gPhat G i T L aq y = p)
    (hκ : (D.κ : ℝ) * |p| = p) (hκ' : (D.κ : ℝ) * p = |p|)
    (hκU : (LU.I.κ : ℝ) * |p| = p) (hκO : (LO.I.κ : ℝ) * |p| = p)
    (hnorm : D.factor.realValue (Fin.append (Fin.append ord (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (W : ℝ → ℝ) (hWL : W θL = vL) (hWR : W θR = vR)
    (hv : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * D.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles D.a D.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hvU : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * LU.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles aq LU.I.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hvO : ∀ θ ∈ Icc θL θR, HasDerivAt W
      (p * LO.factor.realValue (Fin.append (Fin.append ord
        (logTrajProfiles aq LO.I.β χ θ (W θ))) (fun _ : Fin 1 => (0 : ℝ)))) θ)
    (hbase : y ∈ gNBase G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ) :
    gNMismatch G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ y = 0 := by
  obtain ⟨⟨⟨⟨hslope, hf, hb⟩, hl⟩, hm⟩, hdom, _⟩ := hbase
  set τ := gTrim G i T L aq ΔW κ y with hτdef
  have hτ : 0 < τ := div_pos hΔW hslope.2
  have hsub : ∀ {u w : ℝ}, θL ≤ u → w ≤ θR → ∀ ϑ ∈ Icc u w, ϑ ∈ Icc θL θR :=
    fun hu hw ϑ hϑ => ⟨hu.trans hϑ.1, hϑ.2.trans hw⟩
  have hmid : θL + Δ + τ < θR - Δ - τ := by
    have h := (undampedMixedDomain_facts D.spec M.amp M.inRad M.pSlack M.maxSlope _ hm).1
    simp only [gNMArgs, argsFrom_length] at h
    rw [hΘL, hΘR] at h
    linarith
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
  have hcv3 : gnv3 G i T L aq D M1 Δ LU MU ΔW κ y = W (θL + Δ + τ) := by
    have hx : layerArgsFrom LU aq ord p χ (θL + Δ) (W (θL + Δ)) (θL + Δ + τ) ∈ MU.domain := by
      have := hl
      simp only [mem_preimage, gNLArgs, hord, hphat, hchi, hΘL, hcv1] at this
      exact this
    have h := layer_transfer_flat LU MU aq hFU ord p χ hκU W (θL + Δ) (θL + Δ + τ)
      (by linarith) (fun ϑ hϑ => hvU ϑ (hsub (by linarith) (by linarith) ϑ hϑ)) hx
    simp only [gnv3, gNLArgs, hord, hphat, hchi, hΘL, hcv1]
    rw [MU.kernel_transfer, h]
    ring
  have hcv4 : gnv4 G i j T L aq D M1 Δ LU MU M ΔW κ y = W (θR - Δ - τ) := by
    have hx : argsFrom D ord p χ (θL + Δ + τ) (W (θL + Δ + τ)) (θR - Δ - τ) ∈ M.domain := by
      have := hm
      simp only [mem_preimage, gNMArgs, hord, hphat, hchi, hΘL, hΘR, hcv3] at this
      exact this
    have h := argsFrom_transfer D M ord p hκ hκ' χ W (θL + Δ + τ) (θR - Δ - τ) hmid
      (fun ϑ hϑ => hv ϑ (hsub (by linarith) (by linarith) ϑ hϑ)) hnorm hx
    simp only [gnv4, gNMArgs, hord, hphat, hchi, hΘL, hΘR, hcv3]
    rw [M.kernel_transfer, h]
    ring
  have hmain : MO.solution (gNMain G i j T L aq D M1 Δ LU MU M LO ΔW κ y) 1 =
      W (θR - Δ) - W (θR - Δ - τ) - p * ((θR - Δ) - (θR - Δ - τ)) := by
    have hx : layerArgsFrom LO aq ord p χ (θR - Δ - τ) (W (θR - Δ - τ)) (θR - Δ) ∈ MO.domain := by
      have := hdom
      simp only [mem_preimage, gNMain, hord, hphat, hchi, hΘR, hcv4] at this
      exact this
    have h := layer_transfer_flat LO MO aq hFO ord p χ hκO W (θR - Δ - τ) (θR - Δ)
      (by linarith) (fun ϑ hϑ => hvO ϑ (hsub (by linarith) (by linarith) ϑ hϑ)) hx
    simp only [gNMain, hord, hphat, hchi, hΘR, hcv4]
    exact h
  show gNOutput G i j T L aq D M1 M2 Δ LU MU M ΔW κ y -
    MO.kernel.transfer (gNMain G i j T L aq D M1 Δ LU MU M LO ΔW κ y) = 0
  rw [MO.kernel_transfer, hmain, gNOutput, hcv2, hcv4, hphat]
  ring

#print axioms gNPresentation
#print axioms gN_zero_on_path

end Hilbert16.TerminalAnnuli
