import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.EndpointIntegrals.EndpointIdentities
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3Slow
import Hilbert16.TerminalAnnuli.L3SlowStraight
import Hilbert16.TerminalAnnuli.L3Straighten
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogAtlas
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.MixedField
/-!
# Actual subarcs represented by one-rate letters

For an actual subarc, the one-rate letter mismatch in the proposed right
endpoint splits as chart state minus a flow side depending on the endpoint
only through its chart clock. The flow side is differentiable by analyticity
of the one-rate transfer, so the mismatch has the chart-state differential
up to a clock multiple; the atlas regularity direction killing the clock but
not the state makes it nonzero. With vanishing along every actual path, the
generic endpoint-tie machine represents the subarc.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (M : LayerRoom L.spec)

section RightFactor

variable (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
  (V : PolynomialVectorField) (eL : Plane)

/-- The right chart clock of a physical point. -/
def gRClock (z : Plane) : ℝ :=
  G.clock j (Fin.append (G.param V) (planeCoordinates z))

/-- The right chart state of a physical point. -/
def gRState (z : Plane) : ℝ :=
  G.state j (Fin.append (G.param V) (planeCoordinates z))

/-- The flow side of the mismatch as a function of the right clock. -/
def gFlowSide (ord : Space k) (p : ℝ) (χ : Space r) (θL vL : ℝ) (ϑ : ℝ) : ℝ :=
  vL + p * (ϑ - θL) +
    M.kernel.transfer (layerArgsFrom L aq ord p χ θL vL ϑ)

theorem gat_letter_pt (z : Plane) :
    gat (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      G.param V := by
  simp [gat, genLayerParam]

theorem gend_letter_pt (z : Plane) :
    gend (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      endpointPair eL z := by
  simp [gend]

theorem gleftPt_letter_pt (z : Plane) :
    gleftPt (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      Fin.append (G.param V) (planeCoordinates eL) := by
  simp [gleftPt, gat_letter_pt, gend_letter_pt, leftPlaneL_apply]

theorem grightPt_letter_pt (z : Plane) :
    grightPt (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      Fin.append (G.param V) (planeCoordinates z) := by
  simp [grightPt, gat_letter_pt, gend_letter_pt, rightPlaneL_apply]

theorem gThetaR_eq (z : Plane) :
    gΘR j (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      gRClock G j V z := by
  simp [gΘR, gRClock, grightPt_letter_pt]

theorem gUpsilonR_eq (z : Plane) :
    gΥR j (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      gRState G j V z := by
  simp [gΥR, gRState, grightPt_letter_pt]

/-- Left clock values do not see the right endpoint. -/
theorem gThetaL_const (w eR : Plane) :
    gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  simp [gΘL, gleftPt_letter_pt]

/-- Left state values do not see the right endpoint. -/
theorem gUpsilonL_const (w eR : Plane) :
    gΥL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gΥL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  simp [gΥL, gleftPt_letter_pt]

/-- Straightened slow amplitudes do not see the right endpoint. -/
theorem gYsL_const (w eR : Plane) :
    gYsL G i L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gYsL G i L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  funext s
  simp only [gYsL]
  rw [gchi_letter, gchi_letter,
    gThetaL_const G i ordF ampF chiF V eL w eR,
    gUpsilonL_const G i ordF ampF chiF V eL w eR]

/-- The proposed slope does not see the right endpoint. -/
theorem gPhat_const (w eR : Plane) :
    gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  have e : gYsL G i L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gYsL G i L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) :=
    gYsL_const G i L aq ordF ampF chiF V eL w eR
  simp only [gPhat, gBhat, gXsL, gA, geta_letter, gord_letter, e]

/-- The mismatch at a varying right endpoint is state minus flow side. -/
theorem gMismatch_right (z : Plane) (θL vL P0 : ℝ)
    (hΘL : ∀ w : Plane,
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = θL)
    (hΥL : ∀ w : Plane,
      gΥL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = vL)
    (hP : ∀ w : Plane,
      gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = P0) :
    gMismatch G i j T L aq M
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      gRState G j V z - gFlowSide L aq M (ordF (A.parameter V)) P0
        (chiF (A.parameter V)) θL vL (gRClock G j V z) := by
  have hb := gBranch_eq_layerArgsFrom G i j T L aq ordF ampF chiF V eL z θL vL
    (gRClock G j V z) P0 (hΘL z) (hΥL z) (gThetaR_eq G j ordF ampF chiF V eL z) (hP z)
  have hLen : gLen i j (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair eL z)) = gRClock G j V z - θL := by
    unfold gLen
    rw [gThetaR_eq G j ordF ampF chiF V eL z, hΘL z]
  unfold gMismatch gOutput gFlowSide
  rw [hb, M.kernel_transfer, gUpsilonR_eq G j ordF ampF chiF V eL z, hΥL z, hP z,
    hLen]
  ring

/-- Passage arguments at a varying right clock are analytic. -/
theorem layerArgsAt_analytic (ord : Space k) (p : ℝ) (χ : Space r) (θL vL ϑ : ℝ) :
    AnalyticAt ℝ (fun ϑ => layerArgsFrom L aq ord p χ θL vL ϑ) ϑ := by
  have h := layerArgsFrom_analytic (y := ϑ) L aq (ord := fun _ : ℝ => ord)
    (p := fun _ => p) (χ := fun _ => χ) (θL := fun _ => θL) (vL := fun _ => vL)
    (θR := fun x => x) analyticAt_const analyticAt_const analyticAt_const
    analyticAt_const analyticAt_const analyticAt_id
  exact h

end RightFactor

/-- An actual subarc is represented by a one-rate letter once the mismatch
vanishes along every actual path with admitted ends. -/
theorem gen_layer_terminal_subarc
    (hthr : 0 < M.thr) (lib : RetestablePrimitiveLibrary (.layer L.spec (M.certificate hthr)))
    (sys : TerminalLetterSystem (gPresentation G i j T L aq M))
    (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hu : 0 < (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2)
    (hbase : Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair (curve start) (curve finish)) ∈ gBase G i j T L aq M)
    (hzero : ∀ (γ : ℝ → Plane) (α β : ℝ), α < β →
      (∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s) →
      (∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈
        P.region) →
      Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair (γ α) (γ β)) ∈
        gBase G i j T L aq M →
      gMismatch G i j T L aq M (Fin.append (genLayerParam G ordF ampF chiF V)
        (endpointPair (γ α) (γ β))) = 0) :
    Nonempty (TerminalSubarc
      (gLetter G i j T L aq M hthr lib sys ordF ampF chiF) V curve start finish) := by
  set eL := curve start with heL
  set eR := curve finish with heR
  set θL0 := gΘL i (Fin.append (genLayerParam G ordF ampF chiF V)
    (endpointPair eL eR)) with hθL0
  set vL0 := gΥL i (Fin.append (genLayerParam G ordF ampF chiF V)
    (endpointPair eL eR)) with hvL0
  set P0 := gPhat G i T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
    (endpointPair eL eR)) with hP0
  have hΘLc : ∀ w : Plane,
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
        θL0 := fun w => by
    rw [hθL0]
    exact gThetaL_const G i ordF ampF chiF V eL w eR
  have hΥLc : ∀ w : Plane,
      gΥL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
        vL0 := fun w => by
    rw [hvL0]
    exact gUpsilonL_const G i ordF ampF chiF V eL w eR
  have hPc : ∀ w : Plane,
      gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
        P0 := fun w => by
    rw [hP0]
    exact gPhat_const G i T L aq ordF ampF chiF V eL w eR
  have hbase' : Fin.append
      ((gLetter G i j T L aq M hthr lib sys ordF ampF chiF).parameter V)
      (endpointPair (curve start) (curve finish)) ∈
      (gLetter G i j T L aq M hthr lib sys ordF ampF chiF).presentation.arguments.base :=
    hbase
  set Lt := gLetter G i j T L aq M hthr lib sys ordF ampF chiF with hLt
  refine terminal_subarc_of_vanishing P _ V curve start finish h hbase' ?_ ?_
  · intro γ α β hαβ hγ hreg hbaseγ
    have hmem : Fin.append (genLayerParam G ordF ampF chiF V)
        (endpointPair (γ α) (γ β)) ∈ gBase G i j T L aq M := hbaseγ
    have hz := hzero γ α β hαβ hγ hreg hmem
    show gMismatch G i j T L aq M (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair (γ α) (γ β))) = 0
    exact hz
  · -- transverse regularity from the atlas
    have hφeq : (fun z => Lt.presentation.physicalMismatch
          (Fin.append (Lt.parameter V) (endpointPair (curve start) z))) =
        fun z => gRState G j V z - gFlowSide L aq M (ordF (A.parameter V)) P0
          (chiF (A.parameter V)) θL0 vL0 (gRClock G j V z) := by
      funext z
      show gMismatch G i j T L aq M (Fin.append (genLayerParam G ordF ampF chiF V)
        (endpointPair eL z)) = _
      exact gMismatch_right G i j T L aq M ordF ampF chiF V eL z θL0 vL0 P0
        hΘLc hΥLc hPc
    have hfin_reg : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region :=
      h.admissible finish (right_mem_Icc.mpr h.ordered.le)
    have hdom : gleftPt (Fin.append (genLayerParam G ordF ampF chiF V)
        (endpointPair eL eR)) ∈ G.domain i ∧
        grightPt (Fin.append (genLayerParam G ordF ampF chiF V)
        (endpointPair eL eR)) ∈ G.domain j :=
      hbase.1.1.1
    have hfindom : Fin.append (G.param V) (planeCoordinates eR) ∈ G.domain j := by
      have h2 := hdom.2
      rw [grightPt_letter_pt G ordF ampF chiF V eL eR] at h2
      simpa [heR] using h2
    have hfinU : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region := by
      simpa [heR] using hfin_reg
    obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ :=
      G.regular V hV j eR hfinU hfindom (by simpa [heR] using hu)
    have hargs_dom : layerArgsFrom L aq (ordF (A.parameter V)) P0
        (chiF (A.parameter V)) θL0 vL0 (gRClock G j V eR) ∈ M.domain := by
      have hb := gBranch_eq_layerArgsFrom G i j T L aq ordF ampF chiF V eL eR θL0
        vL0 (gRClock G j V eR) P0 (hΘLc eR) (hΥLc eR)
        (gThetaR_eq G j ordF ampF chiF V eL eR) (hPc eR)
      have h2 : gBranch G i j T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
          (endpointPair eL eR)) ∈ M.domain := hbase.2
      rw [hb] at h2
      exact h2
    have hflow_d : DifferentiableAt ℝ
        (gFlowSide L aq M (ordF (A.parameter V)) P0 (chiF (A.parameter V)) θL0 vL0)
        (gRClock G j V eR) := by
      have htr := (M.transfer_analytic _ hargs_dom).comp
        (layerArgsAt_analytic L aq (ordF (A.parameter V)) P0
          (chiF (A.parameter V)) θL0 vL0 _)
      have han : AnalyticAt ℝ (gFlowSide L aq M (ordF (A.parameter V)) P0
          (chiF (A.parameter V)) θL0 vL0) (gRClock G j V eR) := by
        unfold gFlowSide
        exact ((analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub
          analyticAt_const))).add htr)
      exact han.differentiableAt
    set Ψ' := deriv (gFlowSide L aq M (ordF (A.parameter V)) P0
      (chiF (A.parameter V)) θL0 vL0) (gRClock G j V eR) with hΨ'
    have hΘ' : HasFDerivAt (fun z => gRClock G j V z) dΘ eR := hΘ
    have hΥ' : HasFDerivAt (fun z => gRState G j V z) dΥ eR := hΥ
    have hφd : HasFDerivAt (fun z => gRState G j V z -
        gFlowSide L aq M (ordF (A.parameter V)) P0 (chiF (A.parameter V)) θL0 vL0
          (gRClock G j V z)) (dΥ - Ψ' • dΘ) eR :=
      hΥ'.sub (hflow_d.hasDerivAt.comp_hasFDerivAt eR hΘ')
    have hℓw : (dΥ - Ψ' • dΘ) w ≠ 0 := by
      have e : (dΥ - Ψ' • dΘ) w = dΥ w := by
        simp [hw0]
      rw [e]
      exact hwne
    have hfd : fderiv ℝ (fun z => gRState G j V z -
        gFlowSide L aq M (ordF (A.parameter V)) P0 (chiF (A.parameter V)) θL0 vL0
          (gRClock G j V z)) eR = dΥ - Ψ' • dΘ := hφd.fderiv
    have hne : fderiv ℝ (fun z => gRState G j V z -
        gFlowSide L aq M (ordF (A.parameter V)) P0 (chiF (A.parameter V)) θL0 vL0
          (gRClock G j V z)) eR ≠ 0 := by
      rw [hfd]
      intro h0
      exact hℓw (by rw [h0]; rfl)
    have hfin : curve finish = eR := (heR).symm
    rw [hφeq]
    simpa [hfin] using hne

#print axioms gen_layer_terminal_subarc

end Hilbert16.TerminalAnnuli
