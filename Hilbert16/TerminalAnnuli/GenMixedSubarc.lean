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
import Hilbert16.TerminalAnnuli.ArgsFrom
import Hilbert16.TerminalAnnuli.CompSubarc
import Hilbert16.TerminalAnnuli.GenAtlas
import Hilbert16.TerminalAnnuli.GenLayerArgs
import Hilbert16.TerminalAnnuli.GenLayerLetter
import Hilbert16.TerminalAnnuli.GenLayerPathZero
import Hilbert16.TerminalAnnuli.GenLayerSubarc
import Hilbert16.TerminalAnnuli.GenMixedArgs
import Hilbert16.TerminalAnnuli.GenMixedLetter
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
/-!
# Actual subarcs represented by trimmed mixed letters

The trim length depends only on the left endpoint. The trimmed mixed
mismatch, as a function of the proposed right endpoint, is the backward mixed
passage of the right chart values minus a function of the right clock; the
backward passage has nonzero derivative in its initial state, so on the atlas
direction that keeps the clock fixed the derivative of the mismatch is nonzero.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR mL mR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (D : LogSpecData mL mR r k) (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
  (ΔW κ : ℝ) (M : MixedRoom D.spec) (Tmax : ℝ)

section RightFactor

variable (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
  (V : PolynomialVectorField) (eL : Plane)

theorem gTrim_const (w eR : Plane) :
    gTrim G i T L aq ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gTrim G i T L aq ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  unfold gTrim
  rw [gPhat_const G i T L aq ordF ampF chiF V eL w eR]

theorem gmv1_const (w eR : Plane) :
    gmv1 G i T L aq D M1 ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gmv1 G i T L aq D M1 ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  unfold gmv1
  rw [gord_letter, gord_letter, gchi_letter, gchi_letter,
    gTrim_const G i T L aq ΔW κ ordF ampF chiF V eL w eR,
    gPhat_const G i T L aq ordF ampF chiF V eL w eR,
    gThetaL_const G i ordF ampF chiF V eL w eR,
    gUpsilonL_const G i ordF ampF chiF V eL w eR]

/-- The trimmed mixed mismatch at a varying right endpoint. -/
theorem gMMismatch_right (z : Plane) (θL P0 Δ0 v1 : ℝ)
    (hΘL : ∀ w : Plane,
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = θL)
    (hP : ∀ w : Plane,
      gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = P0)
    (hΔ : ∀ w : Plane, gTrim G i T L aq ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = Δ0)
    (hv1 : ∀ w : Plane, gmv1 G i T L aq D M1 ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = v1) :
    gMMismatch G i j T L aq D M1 M2 ΔW κ M
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      bwdPass D M2 Δ0 (ordF (A.parameter V)) P0 (chiF (A.parameter V))
          (gRClock G j V z) (gRState G j V z) -
        (v1 + P0 * ((gRClock G j V z - Δ0) - (θL + Δ0)) +
          M.kernel.transfer (argsFrom D (ordF (A.parameter V)) P0
            (chiF (A.parameter V)) (θL + Δ0) v1 (gRClock G j V z - Δ0))) := by
  unfold gMMismatch gMOutput gmv2 gMCompArgs
  rw [hv1 z, hΔ z, gord_letter, gchi_letter, hP z, hΘL z,
    gThetaR_eq G j ordF ampF chiF V eL z, gUpsilonR_eq G j ordF ampF chiF V eL z]
  ring

end RightFactor

/-- An actual subarc is represented by a trimmed mixed letter once the
mismatch vanishes along every actual path with admitted ends. -/
theorem gen_mixed_terminal_subarc
    (lib : RetestablePrimitiveLibrary (.mixed D.spec (M.certificate rfl)))
    (sys : TerminalLetterSystem (gMPresentation G i j T L aq D M1 M2 ΔW κ M Tmax))
    (hΔW : 0 < ΔW)
    (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
    (V : PolynomialVectorField) (hV : V.DegreeLE d)
    (curve : ℝ → Plane) (start finish : ℝ)
    (h : ScalarSubarc P V curve start finish)
    (hu : 0 < (P.coordinate
      (Fin.append (A.parameter V) (planeCoordinates (curve finish)))).2)
    (hκ : (D.κ : ℝ) * |gPhat G i T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair (curve start) (curve finish)))| =
      gPhat G i T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
        (endpointPair (curve start) (curve finish))))
    (hκ' : (D.κ : ℝ) * gPhat G i T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair (curve start) (curve finish))) =
      |gPhat G i T L aq (Fin.append (genLayerParam G ordF ampF chiF V)
        (endpointPair (curve start) (curve finish)))|)
    (hnorm : D.factor.realValue (Fin.append (Fin.append (ordF (A.parameter V)) (0 : Space r))
      (fun _ : Fin 1 => (0 : ℝ))) = 1)
    (hbase : Fin.append (genLayerParam G ordF ampF chiF V)
      (endpointPair (curve start) (curve finish)) ∈ gMBase G i j T L aq D M1 M2 ΔW κ M Tmax)
    (hzero : ∀ (γ : ℝ → Plane) (α β : ℝ), α < β →
      (∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s) →
      (∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈
        P.region) →
      Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair (γ α) (γ β)) ∈
        gMBase G i j T L aq D M1 M2 ΔW κ M Tmax →
      gMMismatch G i j T L aq D M1 M2 ΔW κ M
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair (γ α) (γ β))) = 0) :
    Nonempty (TerminalSubarc
      (gMLetter G i j T L aq D M1 M2 ΔW κ M Tmax lib sys ordF ampF chiF)
      V curve start finish) := by
  set eL := curve start with heL
  set eR := curve finish with heR
  set y₀ := Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR) with hy₀
  set θL0 := gΘL i y₀ with hθL0
  set P0 := gPhat G i T L aq y₀ with hP0
  set Δ0 := gTrim G i T L aq ΔW κ y₀ with hΔ0
  set v1 := gmv1 G i T L aq D M1 ΔW κ y₀ with hv1
  set ord := ordF (A.parameter V) with hord
  set χ := chiF (A.parameter V) with hχ
  have hΘLc : ∀ w : Plane,
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = θL0 :=
    fun w => gThetaL_const G i ordF ampF chiF V eL w eR
  have hPc : ∀ w : Plane,
      gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = P0 :=
    fun w => gPhat_const G i T L aq ordF ampF chiF V eL w eR
  have hΔc : ∀ w : Plane, gTrim G i T L aq ΔW κ
      (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = Δ0 :=
    fun w => gTrim_const G i T L aq ΔW κ ordF ampF chiF V eL w eR
  have hv1c : ∀ w : Plane, gmv1 G i T L aq D M1 ΔW κ
      (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = v1 :=
    fun w => gmv1_const G i T L aq D M1 ΔW κ ordF ampF chiF V eL w eR
  set Lt := gMLetter G i j T L aq D M1 M2 ΔW κ M Tmax lib sys ordF ampF chiF with hLt
  have hbase' : Fin.append (Lt.parameter V) (endpointPair (curve start) (curve finish)) ∈
      Lt.presentation.arguments.base := hbase
  refine terminal_subarc_of_vanishing P _ V curve start finish h hbase' ?_ ?_
  · intro γ α β hαβ hγ hreg hbaseγ
    exact hzero γ α β hαβ hγ hreg hbaseγ
  set Bf : ℝ × ℝ → ℝ := fun q => bwdPass D M2 Δ0 ord P0 χ q.1 q.2 with hBf
  set Ψ : ℝ → ℝ := fun ϑ => v1 + P0 * ((ϑ - Δ0) - (θL0 + Δ0)) +
    M.kernel.transfer (argsFrom D ord P0 χ (θL0 + Δ0) v1 (ϑ - Δ0)) with hΨ
  have hφeq : (fun z => Lt.presentation.physicalMismatch
        (Fin.append (Lt.parameter V) (endpointPair (curve start) z))) =
      fun z => Bf (gRClock G j V z, gRState G j V z) - Ψ (gRClock G j V z) := by
    funext z
    show gMMismatch G i j T L aq D M1 M2 ΔW κ M
      (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) = _
    exact gMMismatch_right G i j T L aq D M1 M2 ΔW κ M ordF ampF chiF V eL z θL0 P0 Δ0 v1
      hΘLc hPc hΔc hv1c
  rw [hφeq]
  obtain ⟨⟨hslope, _, hb2⟩, hdom, hchk, -⟩ := hbase
  have hΔpos : 0 < Δ0 := div_pos hΔW hslope.2
  have hfinU : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region :=
    h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  have hfindom : Fin.append (G.param V) (planeCoordinates eR) ∈ G.domain j := by
    have h2 := hslope.1.1.1.2
    rw [grightPt_letter_pt G ordF ampF chiF V eL eR] at h2
    exact h2
  obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ := G.regular V hV j eR hfinU hfindom hu
  set q₀ : ℝ × ℝ := (gRClock G j V eR, gRState G j V eR) with hq₀
  have hΘR0 : gΘR j y₀ = q₀.1 := gThetaR_eq G j ordF ampF chiF V eL eR
  have hΥR0 : gΥR j y₀ = q₀.2 := gUpsilonR_eq G j ordF ampF chiF V eL eR
  have hord0 : gord y₀ = ord := gord_letter G ordF ampF chiF V _
  have hchi0 : gchi y₀ = χ := gchi_letter G ordF ampF chiF V _
  have h2 : argsFrom D.reverse ord (-P0) χ (-q₀.1) q₀.2 (-q₀.1 + Δ0) ∈ M2.domain := by
    have := hb2
    simp only [mem_preimage, gMBwdArgs] at this
    rw [hord0, hchi0, hΘR0, hΥR0] at this
    exact this
  have h1 : argsFrom D ord P0 χ (q₀.1 - Δ0) (bwdPass D M2 Δ0 ord P0 χ q₀.1 q₀.2) q₀.1 ∈
      M1.domain := by
    have := hchk
    simp only [mem_preimage, gMCheckArgs, gmv2] at this
    rw [hord0, hchi0, hΘR0, hΥR0] at this
    exact this
  obtain ⟨_, hbv⟩ := bwd_state_deriv D M1 M2 Δ0 hΔpos ord P0 hκ hκ' χ hnorm q₀.1 q₀.2 h2 h1
  have hBf_an : AnalyticAt ℝ Bf q₀ := by
    have ha : AnalyticAt ℝ (fun q : ℝ × ℝ => argsFrom D.reverse ord (-P0) χ (-q.1) q.2
        (-q.1 + Δ0)) q₀ :=
      argsFrom_analytic D.reverse analyticAt_const analyticAt_const analyticAt_const
        analyticAt_fst.neg analyticAt_snd (analyticAt_fst.neg.add analyticAt_const)
    simp only [hBf, bwdPass]
    exact (analyticAt_snd.add analyticAt_const).add (AnalyticAt.comp
      (g := fun x => M2.solution x 1)
      (f := fun q : ℝ × ℝ => argsFrom D.reverse ord (-P0) χ (-q.1) q.2 (-q.1 + Δ0))
      (M2.transfer_analytic _ h2) ha)
  have hBfd := hBf_an.differentiableAt.hasFDerivAt
  have hpartial : fderiv ℝ Bf q₀ ((0 : ℝ), (1 : ℝ)) =
      deriv (fun w => bwdPass D M2 Δ0 ord P0 χ q₀.1 w) q₀.2 := by
    have hline : HasDerivAt (fun w : ℝ => ((q₀.1, w) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) q₀.2 :=
      (hasDerivAt_const q₀.2 q₀.1).prodMk (hasDerivAt_id q₀.2)
    have hc := hBfd.comp_hasDerivAt q₀.2 hline
    exact (hc.deriv).symm
  have hΨd : DifferentiableAt ℝ Ψ (gRClock G j V eR) := by
    have hdom' : argsFrom D ord P0 χ (θL0 + Δ0) v1 (gRClock G j V eR - Δ0) ∈ M.domain := by
      have := hdom
      simp only [mem_preimage, gMCompArgs] at this
      rw [hord0, hchi0, hΘR0] at this
      exact this
    have ha : AnalyticAt ℝ (fun ϑ : ℝ => argsFrom D ord P0 χ (θL0 + Δ0) v1 (ϑ - Δ0))
        (gRClock G j V eR) :=
      argsFrom_analytic D analyticAt_const analyticAt_const analyticAt_const
        analyticAt_const analyticAt_const (analyticAt_id.sub analyticAt_const)
    have htr := AnalyticAt.comp (g := fun x => M.solution x 1)
      (f := fun ϑ : ℝ => argsFrom D ord P0 χ (θL0 + Δ0) v1 (ϑ - Δ0))
      (M.transfer_analytic _ hdom') ha
    have han : AnalyticAt ℝ Ψ (gRClock G j V eR) := by
      simp only [hΨ]
      exact (analyticAt_const.add (analyticAt_const.mul ((analyticAt_id.sub
        analyticAt_const).sub analyticAt_const))).add htr
    exact han.differentiableAt
  have hΘ' : HasFDerivAt (fun z => gRClock G j V z) dΘ eR := hΘ
  have hΥ' : HasFDerivAt (fun z => gRState G j V z) dΥ eR := hΥ
  have hφd : HasFDerivAt (fun z => Bf (gRClock G j V z, gRState G j V z) -
      Ψ (gRClock G j V z))
      ((fderiv ℝ Bf q₀).comp (dΘ.prod dΥ) - deriv Ψ (gRClock G j V eR) • dΘ) eR := by
    have hh1 : HasFDerivAt (fun z => Bf (gRClock G j V z, gRState G j V z))
        ((fderiv ℝ Bf q₀).comp (dΘ.prod dΥ)) eR :=
      HasFDerivAt.comp (g := Bf) (f := fun z => (gRClock G j V z, gRState G j V z)) eR hBfd
        (hΘ'.prodMk hΥ')
    exact hh1.sub (hΨd.hasDerivAt.comp_hasFDerivAt eR hΘ')
  show fderiv ℝ _ (curve finish) ≠ 0
  rw [← heR, hφd.fderiv]
  intro h0
  have hval := congrArg (fun Lm : Plane →L[ℝ] ℝ => Lm w) h0
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.smul_apply, hw0, smul_zero,
    sub_zero, ContinuousLinearMap.zero_apply] at hval
  have hsmul : ((0 : ℝ), dΥ w) = dΥ w • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsmul, map_smul, hpartial, smul_eq_mul] at hval
  exact mul_ne_zero hwne hbv hval

#print axioms gen_mixed_terminal_subarc

end Hilbert16.TerminalAnnuli
