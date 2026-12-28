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
import Hilbert16.TerminalAnnuli.GenMixedSubarc
import Hilbert16.TerminalAnnuli.GenN
import Hilbert16.TerminalAnnuli.GenOLetter
import Hilbert16.TerminalAnnuli.GenOSubarc
import Hilbert16.TerminalAnnuli.GenericSubarc
import Hilbert16.TerminalAnnuli.L3Amp
import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.LayerArgsFrom
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
import Hilbert16.TerminalAnnuli.MixedTransfer
import Hilbert16.TerminalAnnuli.Passages
/-!
# Actual subarcs represented by chained mixed letters

As a function of the proposed right endpoint, the mismatch is the backward
mixed trim of the right chart values minus a function of the right clock
alone: the left trims, the left one-rate passage and the slope do not see
the right endpoint, and the middle and last passages see it only through
its clock. The backward trim has nonzero derivative in its initial state.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.EndpointIntegrals Set Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (G : GenAtlas P) (i j : Fin G.count)
variable {nL nR mL mR uL uR oL oR r k : ℕ} {S0 : Finset (Fin r)}
variable (T : L3Setup k r S0) (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)
variable (D : LogSpecData mL mR r k) (M1 : MixedRoom D.spec) (M2 : MixedRoom D.reverse.spec)
  (Δ : ℝ) (LU : LogLayerData uL uR S0.card r k) (MU : LayerRoom LU.spec)
  (M : MixedRoom D.spec) (LO : LogLayerData oL oR S0.card r k) (MO : LayerRoom LO.spec)
  (ΔW κ : ℝ)

section RightFactor

variable (ordF : Space a → Space k) (ampF : Space a → ℝ) (chiF : Space a → Space r)
  (V : PolynomialVectorField) (eL : Plane)

theorem gnv3_const (w eR : Plane) :
    gnv3 G i T L aq D M1 Δ LU MU ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) =
      gnv3 G i T L aq D M1 Δ LU MU ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR)) := by
  unfold gnv3 gNLArgs
  rw [gov1_const G i T L aq D M1 Δ ordF ampF chiF V eL w eR, gord_letter, gord_letter,
    gchi_letter, gchi_letter, gPhat_const G i T L aq ordF ampF chiF V eL w eR,
    gThetaL_const G i ordF ampF chiF V eL w eR, gTrim_const G i T L aq ΔW κ ordF ampF chiF V eL w eR]

/-- The flow side of the mismatch as a function of the right clock. -/
def gNFlow (ord : Space k) (P0 : ℝ) (χ : Space r) (θL v3 τ : ℝ) (ϑ : ℝ) : ℝ :=
  (v3 + P0 * ((ϑ - Δ - τ) - (θL + Δ + τ)) +
      M.kernel.transfer (argsFrom D ord P0 χ (θL + Δ + τ) v3 (ϑ - Δ - τ))) + P0 * τ +
    MO.kernel.transfer (layerArgsFrom LO aq ord P0 χ (ϑ - Δ - τ)
      (v3 + P0 * ((ϑ - Δ - τ) - (θL + Δ + τ)) +
        M.kernel.transfer (argsFrom D ord P0 χ (θL + Δ + τ) v3 (ϑ - Δ - τ))) (ϑ - Δ))

theorem gNMismatch_right (z : Plane) (θL P0 v3 τ : ℝ)
    (hΘL : ∀ w : Plane,
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = θL)
    (hP : ∀ w : Plane,
      gPhat G i T L aq (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = P0)
    (hτ : ∀ w : Plane, gTrim G i T L aq ΔW κ
      (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = τ)
    (hv3 : ∀ w : Plane, gnv3 G i T L aq D M1 Δ LU MU ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = v3) :
    gNMismatch G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) =
      bwdPass D M2 Δ (ordF (A.parameter V)) P0 (chiF (A.parameter V))
          (gRClock G j V z) (gRState G j V z) -
        gNFlow aq D Δ M LO MO (ordF (A.parameter V)) P0 (chiF (A.parameter V)) θL v3 τ
          (gRClock G j V z) := by
  unfold gNMismatch gNOutput gov2 gNMain gnv4 gNMArgs gNFlow
  rw [hv3 z, gord_letter, gchi_letter, hP z, hΘL z, hτ z,
    gThetaR_eq G j ordF ampF chiF V eL z, gUpsilonR_eq G j ordF ampF chiF V eL z]
  ring

end RightFactor

/-- An actual subarc is represented by a chained mixed letter once the
mismatch vanishes along every actual path with admitted ends. -/
theorem gen_n_terminal_subarc (hthr : 0 < MO.thr)
    (lib : RetestablePrimitiveLibrary (.layer LO.spec (MO.certificate hthr)))
    (sys : TerminalLetterSystem (gNPresentation G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ))
    (hΔ : 0 < Δ)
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
      (endpointPair (curve start) (curve finish)) ∈ gNBase G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ)
    (hzero : ∀ (γ : ℝ → Plane) (α β : ℝ), α < β →
      (∀ s ∈ Icc α β, HasDerivAt γ (V.toFun (γ s)) s) →
      (∀ s ∈ Icc α β, Fin.append (A.parameter V) (planeCoordinates (γ s)) ∈
        P.region) →
      Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair (γ α) (γ β)) ∈
        gNBase G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ →
      gNMismatch G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair (γ α) (γ β))) = 0) :
    Nonempty (TerminalSubarc
      (gNLetter G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ hthr lib sys ordF ampF chiF)
      V curve start finish) := by
  set eL := curve start with heL
  set eR := curve finish with heR
  set y₀ := Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL eR) with hy₀
  set θL0 := gΘL i y₀ with hθL0
  set P0 := gPhat G i T L aq y₀ with hP0
  set τ0 := gTrim G i T L aq ΔW κ y₀ with hτ0
  set v3 := gnv3 G i T L aq D M1 Δ LU MU ΔW κ y₀ with hv3
  set ord := ordF (A.parameter V) with hord
  set χ := chiF (A.parameter V) with hχ
  have hΘLc : ∀ w : Plane,
      gΘL i (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = θL0 :=
    fun w => gThetaL_const G i ordF ampF chiF V eL w eR
  have hPc : ∀ w : Plane,
      gPhat G i T L aq
        (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = P0 :=
    fun w => gPhat_const G i T L aq ordF ampF chiF V eL w eR
  have hτc : ∀ w : Plane, gTrim G i T L aq ΔW κ
      (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = τ0 :=
    fun w => gTrim_const G i T L aq ΔW κ ordF ampF chiF V eL w eR
  have hv3c : ∀ w : Plane, gnv3 G i T L aq D M1 Δ LU MU ΔW κ
      (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL w)) = v3 :=
    fun w => gnv3_const G i T L aq D M1 Δ LU MU ΔW κ ordF ampF chiF V eL w eR
  set Lt := gNLetter G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ hthr lib sys ordF ampF chiF with hLt
  have hbase' : Fin.append (Lt.parameter V) (endpointPair (curve start) (curve finish)) ∈
      Lt.presentation.arguments.base := hbase
  refine terminal_subarc_of_vanishing P _ V curve start finish h hbase' ?_ ?_
  · intro γ α β hαβ hγ hreg hbaseγ
    exact hzero γ α β hαβ hγ hreg hbaseγ
  set Bf : ℝ × ℝ → ℝ := fun q => bwdPass D M2 Δ ord P0 χ q.1 q.2 with hBf
  set Ψ : ℝ → ℝ := gNFlow aq D Δ M LO MO ord P0 χ θL0 v3 τ0 with hΨ
  have hφeq : (fun z => Lt.presentation.physicalMismatch
        (Fin.append (Lt.parameter V) (endpointPair (curve start) z))) =
      fun z => Bf (gRClock G j V z, gRState G j V z) - Ψ (gRClock G j V z) := by
    funext z
    show gNMismatch G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ
      (Fin.append (genLayerParam G ordF ampF chiF V) (endpointPair eL z)) = _
    exact gNMismatch_right G i j T L aq D M1 M2 Δ LU MU M LO MO ΔW κ ordF ampF chiF V eL z
      θL0 P0 v3 τ0 hΘLc hPc hτc hv3c
  rw [hφeq]
  obtain ⟨⟨⟨⟨hslope, _, hb2⟩, _⟩, hm⟩, hdom, hchk⟩ := hbase
  have hU := hslope.1
  have hfinU : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region :=
    h.admissible finish (right_mem_Icc.mpr h.ordered.le)
  have hfindom : Fin.append (G.param V) (planeCoordinates eR) ∈ G.domain j := by
    have h2 := hU.1.1.2
    rw [grightPt_letter_pt G ordF ampF chiF V eL eR] at h2
    exact h2
  obtain ⟨dΘ, dΥ, hΘ, hΥ, w, hw0, hwne⟩ := G.regular V hV j eR hfinU hfindom hu
  set q₀ : ℝ × ℝ := (gRClock G j V eR, gRState G j V eR) with hq₀
  have hΘR0 : gΘR j y₀ = q₀.1 := gThetaR_eq G j ordF ampF chiF V eL eR
  have hΥR0 : gΥR j y₀ = q₀.2 := gUpsilonR_eq G j ordF ampF chiF V eL eR
  have hord0 : gord y₀ = ord := gord_letter G ordF ampF chiF V _
  have hchi0 : gchi y₀ = χ := gchi_letter G ordF ampF chiF V _
  have h2 : argsFrom D.reverse ord (-P0) χ (-q₀.1) q₀.2 (-q₀.1 + Δ) ∈ M2.domain := by
    have := hb2
    simp only [mem_preimage, gOBwd] at this
    rw [hord0, hchi0, hΘR0, hΥR0] at this
    exact this
  have h1 : argsFrom D ord P0 χ (q₀.1 - Δ) (bwdPass D M2 Δ ord P0 χ q₀.1 q₀.2) q₀.1 ∈
      M1.domain := by
    have := hchk
    simp only [mem_preimage, gOCheck, gov2] at this
    rw [hord0, hchi0, hΘR0, hΥR0] at this
    exact this
  obtain ⟨_, hbv⟩ := bwd_state_deriv D M1 M2 Δ hΔ ord P0 hκ hκ' χ hnorm q₀.1 q₀.2 h2 h1
  have hBf_an : AnalyticAt ℝ Bf q₀ := by
    have ha : AnalyticAt ℝ (fun q : ℝ × ℝ => argsFrom D.reverse ord (-P0) χ (-q.1) q.2
        (-q.1 + Δ)) q₀ :=
      argsFrom_analytic D.reverse analyticAt_const analyticAt_const analyticAt_const
        analyticAt_fst.neg analyticAt_snd (analyticAt_fst.neg.add analyticAt_const)
    simp only [hBf, bwdPass]
    exact (analyticAt_snd.add analyticAt_const).add (AnalyticAt.comp
      (g := fun x => M2.solution x 1)
      (f := fun q : ℝ × ℝ => argsFrom D.reverse ord (-P0) χ (-q.1) q.2 (-q.1 + Δ))
      (M2.transfer_analytic _ h2) ha)
  have hBfd := hBf_an.differentiableAt.hasFDerivAt
  have hpartial : fderiv ℝ Bf q₀ ((0 : ℝ), (1 : ℝ)) =
      deriv (fun w => bwdPass D M2 Δ ord P0 χ q₀.1 w) q₀.2 := by
    have hline : HasDerivAt (fun w : ℝ => ((q₀.1, w) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) q₀.2 :=
      (hasDerivAt_const q₀.2 q₀.1).prodMk (hasDerivAt_id q₀.2)
    have hc := hBfd.comp_hasDerivAt q₀.2 hline
    exact (hc.deriv).symm
  have hΨd : DifferentiableAt ℝ Ψ (gRClock G j V eR) := by
    set ϑ0 := gRClock G j V eR with hϑ0
    have hmid : argsFrom D ord P0 χ (θL0 + Δ + τ0) v3 (ϑ0 - Δ - τ0) ∈ M.domain := by
      have := hm
      simp only [mem_preimage, gNMArgs] at this
      rw [hord0, hchi0, hΘR0] at this
      exact this
    have hmidA : AnalyticAt ℝ (fun ϑ : ℝ => argsFrom D ord P0 χ (θL0 + Δ + τ0) v3 (ϑ - Δ - τ0)) ϑ0 :=
      argsFrom_analytic D analyticAt_const analyticAt_const analyticAt_const analyticAt_const
        analyticAt_const ((analyticAt_id.sub analyticAt_const).sub analyticAt_const)
    have hmidT := AnalyticAt.comp (g := fun x => M.solution x 1)
      (f := fun ϑ : ℝ => argsFrom D ord P0 χ (θL0 + Δ + τ0) v3 (ϑ - Δ - τ0))
      (M.transfer_analytic _ hmid) hmidA
    set v4F : ℝ → ℝ := fun ϑ => v3 + P0 * ((ϑ - Δ - τ0) - (θL0 + Δ + τ0)) +
      M.kernel.transfer (argsFrom D ord P0 χ (θL0 + Δ + τ0) v3 (ϑ - Δ - τ0)) with hv4F
    have hv4A : AnalyticAt ℝ v4F ϑ0 :=
      (analyticAt_const.add (analyticAt_const.mul (((analyticAt_id.sub analyticAt_const).sub
        analyticAt_const).sub analyticAt_const))).add hmidT
    have hmain : layerArgsFrom LO aq ord P0 χ (ϑ0 - Δ - τ0) (v4F ϑ0) (ϑ0 - Δ) ∈ MO.domain := by
      have := hdom
      simp only [mem_preimage, gNMain, gnv4, gNMArgs] at this
      rw [hord0, hchi0, hΘR0] at this
      exact this
    have hmainA : AnalyticAt ℝ (fun ϑ : ℝ => layerArgsFrom LO aq ord P0 χ (ϑ - Δ - τ0) (v4F ϑ)
        (ϑ - Δ)) ϑ0 :=
      layerArgsFrom_analytic LO aq analyticAt_const analyticAt_const analyticAt_const
        ((analyticAt_id.sub analyticAt_const).sub analyticAt_const) hv4A
        (analyticAt_id.sub analyticAt_const)
    have hmainT := AnalyticAt.comp (g := fun x => MO.solution x 1)
      (f := fun ϑ : ℝ => layerArgsFrom LO aq ord P0 χ (ϑ - Δ - τ0) (v4F ϑ) (ϑ - Δ))
      (MO.transfer_analytic _ hmain) hmainA
    have han : AnalyticAt ℝ Ψ ϑ0 := by
      have e : Ψ = fun ϑ => v4F ϑ + P0 * τ0 +
          MO.solution (layerArgsFrom LO aq ord P0 χ (ϑ - Δ - τ0) (v4F ϑ) (ϑ - Δ)) 1 := by
        funext ϑ
        simp only [hΨ, gNFlow, hv4F, MO.kernel_transfer]
      rw [e]
      exact (hv4A.add analyticAt_const).add hmainT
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

#print axioms gen_n_terminal_subarc

end Hilbert16.TerminalAnnuli
