import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.LetterSystems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenLayerSubarc
import Hilbert16.TerminalAnnuli.GenMixedSubarc
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogLetter
import Hilbert16.TerminalAnnuli.LogRecovery
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedCoordinates
import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.ShortLetter
/-!
# Short mixed letters over generalized atlases

Subarcs of bounded clock length use the zero ordinary kernel: the whole
passage is the transfer of a large mixed room without library, computed from
the endpoint values with the straightened slope. Along trajectories the
mismatch vanishes, and its derivative in the right endpoint along the atlas
direction fixing the clock is the state derivative.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR mL mR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (D : LogSpecData mL mR r k) (M1 : MixedRoom D.spec) (Lmax : ℝ)

/-- The mixed passage arguments of the whole subarc. -/
def gMxBranch (y : Space (genParamCount G (k := k) (r := r) + 4)) : MixedPoint D.spec :=
  argsFrom D (gord y) (gPhat G i T L aq y) (gchi y) (gΘL i y) (gΥL i y) (gΘR j y)

/-- The mismatch of a short mixed letter. -/
def gMxMismatch (y : Space (genParamCount G (k := k) (r := r) + 4)) : ℝ :=
  gΥR j y - gΥL i y - gPhat G i T L aq y * gLen i j y -
    M1.kernel.transfer (gMxBranch G i j T L aq D y)

/-- The admitted base of a short mixed letter. -/
def gMxBase : Set (Space (genParamCount G (k := k) (r := r) + 4)) :=
  gUBase G i j T L aq ∩ (gMxBranch G i j T L aq D ⁻¹' M1.domain ∩ {y | gLen i j y < Lmax})

section Analytic

variable {G i j T L aq D M1 Lmax}

theorem gMxBranch_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gUBase G i j T L aq) : AnalyticAt ℝ (gMxBranch G i j T L aq D) y :=
  argsFrom_analytic D (gord_analytic y) (gPhat_analytic G i j T L aq hy.1.1 (gPsiBall_sub T hy.1.2) hy.2)
    (gchi_analytic y) (gΘL_analytic i j hy.1.1) (gΥL_analytic i j hy.1.1)
    (gΘR_analytic i j hy.1.1)

theorem gMxMismatch_analytic {y : Space (genParamCount G (k := k) (r := r) + 4)}
    (hy : y ∈ gMxBase G i j T L aq D M1 Lmax) :
    AnalyticAt ℝ (gMxMismatch G i j T L aq D M1) y :=
  ((((gΥR_analytic i j hy.1.1.1).sub (gΥL_analytic i j hy.1.1.1)).sub
    ((gPhat_analytic G i j T L aq hy.1.1.1 (gPsiBall_sub T hy.1.1.2) hy.1.2).mul
      ((gΘR_analytic i j hy.1.1.1).sub (gΘL_analytic i j hy.1.1.1))))).sub
    ((M1.transfer_analytic _ hy.2.1).comp (gMxBranch_analytic hy.1))

theorem gMxBase_open : IsOpen (gMxBase G i j T L aq D M1 Lmax) := by
  have hc : ContinuousOn (gMxBranch G i j T L aq D) (gUBase G i j T L aq) := fun y hy =>
    (gMxBranch_analytic hy).continuousAt.continuousWithinAt
  have hl : ContinuousOn (gLen (G := G) (k := k) (r := r) i j) (gUBase G i j T L aq) :=
    fun y hy => ((gΘR_analytic i j hy.1.1).sub (gΘL_analytic i j hy.1.1)).continuousAt
      |>.continuousWithinAt
  have h1 := hc.isOpen_inter_preimage (gUBase_open G i j T L aq)
    (undampedMixedDomain_open D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope)
  have h2 := hl.isOpen_inter_preimage (gUBase_open G i j T L aq) (isOpen_Iio (a := Lmax))
  have : gMxBase G i j T L aq D M1 Lmax =
      (gUBase G i j T L aq ∩ gMxBranch G i j T L aq D ⁻¹' M1.domain) ∩
        (gUBase G i j T L aq ∩ gLen (G := G) (k := k) (r := r) i j ⁻¹' Iio Lmax) := by
    ext y; simp only [gMxBase, mem_inter_iff, mem_preimage, mem_setOf_eq, mem_Iio]; tauto
  rw [this]
  exact h1.inter h2

end Analytic

/-- The presentation of a short mixed letter. -/
def gMxPresentation :
    TerminalPresentation (genParamCount G (k := k) (r := r) + 4) 0 where
  kernel := zeroKernel
  arguments := explicitGraph (gMxBase G i j T L aq D M1 Lmax) gMxBase_open
    (fun _ => (0 : Space 0)) (fun _ _ => analyticAt_const)
  argument_admissible := fun _ _ => trivial
  outputCoordinate := gMxMismatch G i j T L aq D M1
  output_analytic := fun _ hy => gMxMismatch_analytic hy
  physicalMismatch := gMxMismatch G i j T L aq D M1
  mismatch_analytic := fun _ hy => gMxMismatch_analytic hy
  tied_identity := fun _ _ => by
    show _ = _ - 0
    rw [sub_zero]

/-- A short mixed letter, given its finite expression system. -/
def gMxLetter (sys : TerminalLetterSystem (gMxPresentation G i j T L aq D M1 Lmax))
    (ord : Space a → Space k) (amp : Space a → ℝ) (χ : Space a → Space r) : TerminalLetter where
  parameterCount := genParamCount G (k := k) (r := r)
  argumentCount := 0
  parameter := genLayerParam G ord amp χ
  presentation := gMxPresentation G i j T L aq D M1 Lmax
  certificate := .ordinary zeroExtension
  expressionSystem := sys

/-- Short mixed letters vanish along straightened trajectories. -/
theorem gMx_zero_on_path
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
    (hbase : y ∈ gMxBase G i j T L aq D M1 Lmax) :
    gMxMismatch G i j T L aq D M1 y = 0 := by
  obtain ⟨_, hdom, _⟩ := hbase
  have hx : argsFrom D ord p χ θL (W θL) θR ∈ M1.domain := by
    have := hdom
    simp only [mem_preimage, gMxBranch, hord, hphat, hchi, hΘL, hΥL, hΘR] at this
    rwa [hWL]
  have hlen : θL < θR := by
    have h := (undampedMixedDomain_facts D.spec M1.amp M1.inRad M1.pSlack M1.maxSlope _ hx).1
    simp only [argsFrom_length] at h
    linarith
  have h := argsFrom_transfer D M1 ord p hκ hκ' χ W θL θR hlen hv hnorm hx
  unfold gMxMismatch gLen
  rw [M1.kernel_transfer]
  simp only [gMxBranch, hord, hphat, hchi, hΘL, hΥL, hΘR, hΥR]
  rw [← hWL, h, hWR]
  ring

section RightFactor

variable (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
  (V : PolynomialVectorField) (eL : Plane)

/-- The mixed flow side as a function of the right clock. -/
def gMxFlowSide (ord : Space k) (p : ℝ) (χ : Space r) (θL vL : ℝ) (ϑ : ℝ) : ℝ :=
  vL + p * (ϑ - θL) + M1.kernel.transfer (argsFrom D ord p χ θL vL ϑ)

theorem gMxMismatch_right (z : Plane) (θL vL P0 : ℝ)
    (hΘL : ∀ w : Plane,
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = θL)
    (hΥL : ∀ w : Plane,
      gΥL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = vL)
    (hP : ∀ w : Plane,
      gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = P0) :
    gMxMismatch G i j T L aq D M1
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      gRState G j V z - gMxFlowSide D M1 (ordF (A.parameter V)) P0
        (chiF (A.parameter V)) θL vL (gRClock G j V z) := by
  unfold gMxMismatch gMxFlowSide gMxBranch gLen
  rw [gord_letter, gchi_letter, hP z, hΘL z, hΥL z,
    gThetaR_eq G j ordF ampF chiF V eL z, gUpsilonR_eq G j ordF ampF chiF V eL z]
  ring

end RightFactor

/-- An actual subarc with admitted short ends is represented by the short
mixed letter once the mismatch vanishes along every actual path. -/
theorem gen_mixed_short_subarc
    (sys : TerminalLetterSystem (gMxPresentation G i j T L aq D M1 Lmax))
    (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hu : 0 < (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2)
    (hbase : Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair (curve start) (curve finish)) ∈ gMxBase G i j T L aq D M1 Lmax)
    (hzero : ∀ (γ : ℝ → Plane) (α β : ℝ), α < β →
      (∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s) →
      (∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈
        P.region) →
      Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair (γ α) (γ β)) ∈
        gMxBase G i j T L aq D M1 Lmax →
      gMxMismatch G i j T L aq D M1
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair (γ α) (γ β))) = 0) :
    Nonempty (TerminalSubarc (gMxLetter G i j T L aq D M1 Lmax sys ordF ampF chiF)
      V curve start finish) := by
  set eL := curve start with heL
  set eR := curve finish with heR
  set y₀ := Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR) with hy₀
  set θL0 := gΘL i y₀ with hθL0
  set vL0 := gΥL i y₀ with hvL0
  set P0 := gPhat G i T L aq y₀ with hP0
  have hΘLc : ∀ w : Plane,
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = θL0 :=
    fun w => gThetaL_const G i ordF ampF chiF V eL w eR
  have hΥLc : ∀ w : Plane,
      gΥL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = vL0 :=
    fun w => gUpsilonL_const G i ordF ampF chiF V eL w eR
  have hPc : ∀ w : Plane,
      gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = P0 :=
    fun w => gPhat_const G i T L aq ordF ampF chiF V eL w eR
  set Lt := gMxLetter G i j T L aq D M1 Lmax sys ordF ampF chiF with hLt
  have hbase' : Fin.append (Lt.parameter V) (endpointPair (curve start) (curve finish)) ∈
      Lt.presentation.arguments.base := hbase
  refine terminal_subarc_of_vanishing P _ V curve start finish h hbase' ?_ ?_
  · intro γ α β hαβ hγ hreg hbaseγ
    exact hzero γ α β hαβ hγ hreg hbaseγ
  have hφeq : (fun z => Lt.presentation.physicalMismatch
        (Fin.append (Lt.parameter V) (endpointPair (curve start) z))) =
      fun z => gRState G j V z - gMxFlowSide D M1 (ordF (A.parameter V)) P0
        (chiF (A.parameter V)) θL0 vL0 (gRClock G j V z) := by
    funext z
    show gMxMismatch G i j T L aq D M1
      (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) = _
    exact gMxMismatch_right G i j T L aq D M1 ordF ampF chiF V eL z θL0 vL0 P0 hΘLc hΥLc hPc
  rw [hφeq]
  obtain ⟨hU, hdom, _⟩ := hbase
  have hfinU : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region :=
    h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  have hfindom : Fin.append (G.param V) (planeCoordinates eR) ∈ G.domain j := by
    have h2 := hU.1.1.2
    rw [grightPt_letter_pt G ordF ampF chiF V eL eR] at h2
    exact h2
  obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ := G.regular V hV j eR hfinU hfindom hu
  have hargs_dom : argsFrom D (ordF (A.parameter V)) P0 (chiF (A.parameter V)) θL0 vL0
      (gRClock G j V eR) ∈ M1.domain := by
    have := hdom
    simp only [mem_preimage, gMxBranch] at this
    rw [gord_letter, gchi_letter, gThetaR_eq G j ordF ampF chiF V eL eR] at this
    exact this
  have hflow_d : DifferentiableAt ℝ
      (gMxFlowSide D M1 (ordF (A.parameter V)) P0 (chiF (A.parameter V)) θL0 vL0)
      (gRClock G j V eR) := by
    have ha : AnalyticAt ℝ (fun ϑ : ℝ => argsFrom D (ordF (A.parameter V)) P0
        (chiF (A.parameter V)) θL0 vL0 ϑ) (gRClock G j V eR) :=
      argsFrom_analytic D analyticAt_const analyticAt_const analyticAt_const
        analyticAt_const analyticAt_const analyticAt_id
    have htr := AnalyticAt.comp (g := fun x => M1.solution x 1)
      (f := fun ϑ : ℝ => argsFrom D (ordF (A.parameter V)) P0 (chiF (A.parameter V))
        θL0 vL0 ϑ) (M1.transfer_analytic _ hargs_dom) ha
    have han : AnalyticAt ℝ (gMxFlowSide D M1 (ordF (A.parameter V)) P0
        (chiF (A.parameter V)) θL0 vL0) (gRClock G j V eR) := by
      unfold gMxFlowSide
      exact (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.sub
        analyticAt_const))).add htr
    exact han.differentiableAt
  have hΘ' : HasFDerivAt (fun z => gRClock G j V z) dΘ eR := hΘ
  have hΥ' : HasFDerivAt (fun z => gRState G j V z) dΥ eR := hΥ
  have hφd : HasFDerivAt (fun z => gRState G j V z -
      gMxFlowSide D M1 (ordF (A.parameter V)) P0 (chiF (A.parameter V)) θL0 vL0
        (gRClock G j V z))
      (dΥ - deriv (gMxFlowSide D M1 (ordF (A.parameter V)) P0 (chiF (A.parameter V))
        θL0 vL0) (gRClock G j V eR) • dΘ) eR :=
    hΥ'.sub (hflow_d.hasDerivAt.comp_hasFDerivAt eR hΘ')
  show fderiv ℝ _ (curve finish) ≠ 0
  rw [← heR, hφd.fderiv]
  intro h0
  have hval := congrArg (fun Lm : Plane →L[ℝ] ℝ => Lm w) h0
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hw0, smul_zero,
    sub_zero, ContinuousLinearMap.zero_apply] at hval
  exact hwne hval

#print axioms gMxPresentation
#print axioms gMx_zero_on_path
#print axioms gen_mixed_short_subarc

end Hilbert16.TerminalAnnuli
