import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastBaseStageDiff.Core
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.PolydiscRoom
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseLate
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.Freeze
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.JointCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Taylor coefficients of the stage difference at an extraction point

At an extraction point of the band after the ratio node whose ratio is at most `W`, the Taylor coefficients in the
extracted small arguments of the difference of the two stage values of a word are bounded by
`M₀ W^{N₀} δ^{-N₀} e^{-a 2^p}`: Cauchy estimates in the extracted slots and in the word shifts on the polydisc of radius
`c₁ δ / W` (`fastStageDiff_polydisc_room`), where the stage comparison bounds the shifted difference.
Source: `08-mixed.tex:646–675,707–768,1130–1135`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem diffTaylor_analyticOnNhd_mixedOutputJet_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (word : List (Fin a)) :
    AnalyticOnNhd ℂ (mixedOutputJet C f word) U := by
  have h := analyticOnNhd_mixedOutputJet_param (X := Unit) C word (F := fun q => f q.2)
    (U := Set.univ ×ˢ U) (isOpen_univ.prod hU) (fun q hq => (hf q.2 hq.2).comp analyticAt_snd)
  intro x hx
  have hmap : AnalyticAt ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S => (((), v) : Unit × _)) x :=
    analyticAt_const.prod analyticAt_id
  exact (h ((), x) ⟨trivial, hx⟩).comp hmap

private theorem diffTaylor_mixedOutputJet_sub_on
    {U : Set (((ℂ × ℂ) × MixedCoefficientPoint S))} (hU : IsOpen U)
    (f g : ((ℂ × ℂ) × MixedCoefficientPoint S) → ℂ)
    (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    (word : List (Fin a)) :
    ∀ x ∈ U, mixedOutputJet C (fun y => f y - g y) word x =
      mixedOutputJet C f word x - mixedOutputJet C g word x := by
  induction word with
  | nil => intro x hx; rfl
  | cons j rest ih =>
      have hF : AnalyticOnNhd ℂ (mixedOutputJet C (fun y => f y - g y) rest) U :=
        diffTaylor_analyticOnNhd_mixedOutputJet_on hU _ (hf.sub hg) rest
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        diffTaylor_analyticOnNhd_mixedOutputJet_on hU f hf rest
      have hH : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        diffTaylor_analyticOnNhd_mixedOutputJet_on hU g hg rest
      intro x hx
      let F := mixedOutputJet C (fun y => f y - g y) rest
      let G := mixedOutputJet C f rest
      let H := mixedOutputJet C g rest
      have hnear : F =ᶠ[nhds x] (fun y => G y - H y) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact ih y hy
      have hright : HasFDerivAt (fun y => G y - H y)
          (fderiv ℂ G x - fderiv ℂ H x) x :=
        ((hG x hx).differentiableAt.hasFDerivAt).sub (hH x hx).differentiableAt.hasFDerivAt
      have hleft := hright.congr_of_eventuallyEq hnear
      have hderiv : fderiv ℂ F x = fderiv ℂ G x - fderiv ℂ H x := hleft.fderiv
      let e := mixedDirection (C.layout (Pi.single j 1))
      change fderiv ℂ F x e = fderiv ℂ G x e - fderiv ℂ H x e
      rw [hderiv]
      simp

private theorem diffTaylor_smallTaylorCoeff_sub {p n : ℕ}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) (β : Fin p → ℕ) :
    smallTaylorCoeff (fun z => f z - g z) y β =
      smallTaylorCoeff f y β - smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  have hfun : (fun z => f z - g z) = f - g := by
    funext z
    rfl
  rw [hfun]
  rw [iteratedFDeriv_sub_apply (i := (multiIndexList β).length)
    (hf.contDiffAt.of_le le_top) (hg.contDiffAt.of_le le_top)]
  simp only [ContinuousMultilinearMap.sub_apply, sub_div]

private theorem diffTaylor_smallTaylorCoeff_congr {p n : ℕ}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (hfg : f =ᶠ[𝓝 y] g) (β : Fin p → ℕ) :
    smallTaylorCoeff f y β = smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  rw [(hfg.iteratedFDeriv ℂ (multiIndexList β).length).eq_of_nhds]

private theorem diffTaylor_room_mono {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p ⊆
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5, h6, _, h8⟩ := hq
  exact ⟨h1, h2, h3, h4, h5, h6, fun h => absurd h (by decide), h8⟩

set_option maxHeartbeats 1600000 in
/-- At an extraction point of the band after the ratio node, inside the rooms with a slot margin, with ratio at most
`W` and at least `300 ε 2^p`, pole margin `δ` and a pole-free detuning disk, the Taylor coefficients in the extracted
small arguments of the two stage values differ by `M₀ W^{N₀} δ^{-N₀} e^{-a 2^p}`.
Source: `08-mixed.tex:646–675,707–768,1130–1135`. -/
theorem fastValue_stage_diff_smallTaylorCoeff (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ (β : Fin (Fintype.card (FastSlotIndex g)) → ℕ),
    (∀ t, β t ≠ 0 → (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early (g.ratioNode.val + 1) t) →
    ∃ (M₀ : ℝ) (N₀ : ℕ), 0 ≤ M₀ ∧ ∀ (p : ℤ) (W δ : ℝ), 1 ≤ W → 0 < δ → δ ≤ 1 →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ (fastChartData A).ordinaryDomain →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 5 / 4 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ ≤ 5 / 4 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤ 5 / 4 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) →
      (∀ t, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early (g.ratioNode.val + 1) t → y.1 t = 0) →
      (fastPoleRatio g (fastExtension D)).Regular y →
      300 * κ.cutoff * (2 : ℝ) ^ p ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      240 ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      -‖(fastPoleRatio g (fastExtension D)).value y‖ / 3 ≤ ((fastPoleRatio g (fastExtension D)).value y).re →
      ‖(fastPoleRatio g (fastExtension D)).value y‖ ≤ W →
      (∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ fastFiberOrder ν →
        δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (fastPoleRatio g (fastExtension D)).value y‖) →
      (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ + δ / (16 * (fastFiberOrder ν : ℝ)) →
        mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value y) z) →
      ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p) y β -
          smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y β‖ ≤
        M₀ * W ^ N₀ * δ⁻¹ ^ N₀ * Real.exp (-(a₀ * 2 ^ p)) := by
  classical
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Vclock := (ℂ × ℂ) × MixedCoefficientPoint S
  obtain ⟨Ks, as, Ps, hKs, has, hcore⟩ := fastBaseValueAt_stage_diff_core h g Φ κ ν
  obtain ⟨c₁, hc₁, hroom⟩ := fastStageDiff_polydisc_room g Φ κ ν
  obtain ⟨K₀, hK₀, hCauchy⟩ := fastTaylorFalse_jointCauchy C word
  refine ⟨as, has, fun β hβ => ?_⟩
  set qorder := word.length + ∑ t, β t with hqorder
  refine ⟨K₀ * Ks * 5 ^ Ps * c₁⁻¹ ^ qorder, Ps + qorder, by positivity, ?_⟩
  intro p W δ hW hδ hδ1 y hOrd hunit hAmp hState hParam hSlots hEarly hReg hcut hbig hsector hCW hsep hfree
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  set r := c₁ * δ / W with hr_def
  have hr : 0 < r := div_pos (mul_pos hc₁ hδ) hWpos
  let early := (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early (g.ratioNode.val + 1)
  let decEarly : DecidablePred early := fun t => Classical.propDecidable (early t)
  letI : DecidablePred early := decEarly
  have hlate : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot := by
    intro ht
    change flagFirstIndex
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).exponent
        (fastPoleRatio g (fastExtension D)).inverseSlot) < g.ratioNode.val + 1 at ht
    have hh := fastPreChart_pole_inverse_late g ν hν
    omega
  let freeze : X → X := fun x => ((fun t => if early t then x.1 t else y.1 t), x.2)
  have hfreeze_y : freeze y = y := by
    apply Prod.ext
    · funext t
      simp [freeze]
    · rfl
  -- the open set where both stage values are holomorphic
  let U := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
  have hUopen : IsOpen U :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p
  have hFf : AnalyticOnNhd ℂ (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2) U :=
    fastBaseValueAt_analytic_joint g Φ κ ν false p
  have hFt : AnalyticOnNhd ℂ (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p q.1 q.2) U :=
    (fastBaseValueAt_analytic_joint g Φ κ ν true p).mono (diffTaylor_room_mono g Φ κ ν p)
  let V : Set (X × Vclock) := {q | q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
    ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
      fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U}
  have hVf := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p hUopen hFf
  have hVt := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p hUopen hFt
  have hVopen : IsOpen V := hVf.1
  -- freezing the late slots
  have hfreezeAna : ∀ x : X, AnalyticAt ℂ freeze x := by
    intro x
    have hslot : AnalyticAt ℂ (fun x' : X => fun t => if early t then x'.1 t else y.1 t) x := by
      apply analyticAt_pi_iff.mpr
      intro t
      by_cases ht : early t
      · simp only [ht, ite_true]
        exact ((ContinuousLinearMap.proj t).comp
          (ContinuousLinearMap.fst ℂ (Fin (Fintype.card (FastSlotIndex g)) → ℂ) (ComplexSpace n))).analyticAt x
      · simp only [ht, ite_false]
        exact analyticAt_const
    exact hslot.prod analyticAt_snd
  let Ψ : X × Vclock → X × Vclock := fun q => (freeze q.1, q.2)
  have hΨ : ∀ q : X × Vclock, AnalyticAt ℂ Ψ q := by
    intro q
    have hp1 : AnalyticAt ℂ (fun r : X × Vclock => r.1) q := analyticAt_fst
    have hp2 : AnalyticAt ℂ (fun r : X × Vclock => r.2) q := analyticAt_snd
    exact ((hfreezeAna q.1).comp hp1).prod hp2
  have hΨcont : Continuous Ψ := continuous_iff_continuousAt.mpr fun q => (hΨ q).continuousAt
  let Vf := Ψ ⁻¹' V
  have hVfopen : IsOpen Vf := hVopen.preimage hΨcont
  let fF : X × Vclock → ℂ := fun q =>
    fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (freeze q.1) q.2
  let fT : X × Vclock → ℂ := fun q =>
    fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p (freeze q.1) q.2
  have hfF : AnalyticOnNhd ℂ fF Vf := fun q hq => (hVf.2 (Ψ q) hq).comp (hΨ q)
  have hfT : AnalyticOnNhd ℂ fT Vf := fun q hq => (hVt.2 (Ψ q) hq).comp (hΨ q)
  let f : X × Vclock → ℂ := fun q => fF q - fT q
  have hf : AnalyticOnNhd ℂ f Vf := hfF.sub hfT
  -- the bound on the polydisc
  set Bnd : ℝ := Ks * (1 + 2 * W + 2 * δ⁻¹) ^ Ps * Real.exp (-(as * 2 ^ p)) with hBnd
  have hboxBound : ∀ x : X, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      ∀ v : Vclock, ‖v‖ < r → (x, v) ∈ Vf ∧ ‖f (x, v)‖ ≤ Bnd := by
    intro x hxOrd hxSlots v hv
    obtain ⟨hq, hamp', hstate', hparam', hslot', hdom', hpf', hmar', hbig', hCW'⟩ :=
      @hroom p W δ hW hδ hδ1 y hOrd hunit hAmp hState hParam hSlots hReg hcut hbig hsector hCW hsep hfree
        early decEarly hlate x hxOrd hxSlots v hv
    have hfr : freeze x = ((fun t => if early t then x.1 t else y.1 t), y.2) := Prod.ext rfl hxOrd
    have hmem : (x, v) ∈ Vf := by
      show (freeze x, v) ∈ V
      rw [hfr]
      exact ⟨hOrd, hq⟩
    refine ⟨hmem, ?_⟩
    have hval := hcore p ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
      (fastCoefficientPoint (fastChartData A) y.2 + v.2) (δ / 2) (by positivity) (by linarith) hamp' hstate'
      hparam' hslot' hdom' hpf' hmar' hbig'
    have hfx : f (x, v) = fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p
          ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) -
        fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν true p
          ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) := by
      show fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (freeze x) v -
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν true p (freeze x) v = _
      rw [hfr]
      rfl
    rw [hfx]
    refine hval.trans ?_
    have hX : 1 + ‖(fastPoleRatio g (fastExtension D)).value
        ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)‖ +
        (δ / 2)⁻¹ ≤ 1 + 2 * W + 2 * δ⁻¹ := by
      rw [inv_div, div_eq_mul_inv]
      linarith
    have hX0 : 0 ≤ 1 + ‖(fastPoleRatio g (fastExtension D)).value
        ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)‖ +
        (δ / 2)⁻¹ := by positivity
    have := pow_le_pow_left₀ hX0 hX Ps
    rw [hBnd]
    gcongr
  have hcoef := hCauchy (Fintype.card (FastSlotIndex g)) n f Vf hVfopen hf y r Bnd hr hboxBound β
  -- identify the jet of the difference with the difference of the frozen values
  have hcenterV : (y, (0 : Vclock)) ∈ Vf :=
    (hboxBound y rfl (fun t => by simpa using hr.le) 0 (by simpa using hr)).1
  have hcenterV' : (y, (0 : Vclock)) ∈ V := by
    have hh := hcenterV
    change (freeze y, (0 : Vclock)) ∈ V at hh
    simpa only [hfreeze_y] using hh
  have hparamF := analyticOnNhd_mixedOutputJet_param C word hVf.1 hVf.2
  have hparamT := analyticOnNhd_mixedOutputJet_param C word hVt.1 hVt.2
  have hValueF : AnalyticAt ℂ (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p) y := by
    have hmap : AnalyticAt ℂ (fun x : X => (x, (0 : Vclock))) y := analyticAt_id.prod analyticAt_const
    exact (hparamF (y, 0) hcenterV').comp (f := fun x : X => (x, (0 : Vclock))) hmap
  have hValueT : AnalyticAt ℂ (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y := by
    have hmap : AnalyticAt ℂ (fun x : X => (x, (0 : Vclock))) y := analyticAt_id.prod analyticAt_const
    exact (hparamT (y, 0) hcenterV').comp (f := fun x : X => (x, (0 : Vclock))) hmap
  have hValueFf : AnalyticAt ℂ (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
      (freeze x)) y := by
    have := hValueF
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  have hValueTf : AnalyticAt ℂ (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p
      (freeze x)) y := by
    have := hValueT
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  have hjet_eq : (fun x : X => mixedOutputJet C (fun v => f (x, v)) word 0) =ᶠ[𝓝 y]
      (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p (freeze x) -
        fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p (freeze x)) := by
    have hnb : ∀ᶠ x in 𝓝 y, (x, (0 : Vclock)) ∈ Vf := by
      have hc : Continuous (fun x : X => (x, (0 : Vclock))) := continuous_id.prodMk continuous_const
      exact hc.continuousAt.preimage_mem_nhds (hVfopen.mem_nhds hcenterV)
    filter_upwards [hnb] with x hx
    let Ux : Set Vclock := {v | (x, v) ∈ Vf}
    have hUx : IsOpen Ux := hVfopen.preimage (continuous_const.prodMk continuous_id)
    have hFx : AnalyticOnNhd ℂ (fun v => fF (x, v)) Ux := fun v hv =>
      (hfF (x, v) hv).comp (analyticAt_const.prod analyticAt_id)
    have hTx : AnalyticOnNhd ℂ (fun v => fT (x, v)) Ux := fun v hv =>
      (hfT (x, v) hv).comp (analyticAt_const.prod analyticAt_id)
    exact diffTaylor_mixedOutputJet_sub_on (C := C) hUx (fun v => fF (x, v)) (fun v => fT (x, v)) hFx hTx word 0 hx
  rw [diffTaylor_smallTaylorCoeff_congr hjet_eq β, diffTaylor_smallTaylorCoeff_sub hValueFf hValueTf β] at hcoef
  have hfrF := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early decEarly
    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p) y β hβ hValueF
  have hfrT := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early decEarly
    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p) y β hβ hValueT
  change smallTaylorCoeff (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
    (freeze x)) y β = _ at hfrF
  change smallTaylorCoeff (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p
    (freeze x)) y β = _ at hfrT
  rw [hfrF, hfrT] at hcoef
  refine hcoef.trans ?_
  -- arithmetic
  have hd1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hbase : 1 + 2 * W + 2 * δ⁻¹ ≤ 5 * (W * δ⁻¹) := by nlinarith
  have hpow : (1 + 2 * W + 2 * δ⁻¹) ^ Ps ≤ 5 ^ Ps * W ^ Ps * δ⁻¹ ^ Ps := by
    calc (1 + 2 * W + 2 * δ⁻¹) ^ Ps ≤ (5 * (W * δ⁻¹)) ^ Ps := pow_le_pow_left₀ (by positivity) hbase _
      _ = 5 ^ Ps * W ^ Ps * δ⁻¹ ^ Ps := by rw [mul_pow, mul_pow]; ring
  have hrq : (r ^ qorder)⁻¹ = c₁⁻¹ ^ qorder * W ^ qorder * δ⁻¹ ^ qorder := by
    rw [hr_def, ← inv_pow, inv_div, div_eq_mul_inv, mul_inv, ← mul_pow, ← mul_pow]
    ring
  have he := Real.exp_pos (-(as * 2 ^ p))
  calc K₀ * Bnd / r ^ qorder = K₀ * Ks * (1 + 2 * W + 2 * δ⁻¹) ^ Ps * (r ^ qorder)⁻¹ *
        Real.exp (-(as * 2 ^ p)) := by rw [hBnd]; ring
    _ ≤ K₀ * Ks * (5 ^ Ps * W ^ Ps * δ⁻¹ ^ Ps) * (c₁⁻¹ ^ qorder * W ^ qorder * δ⁻¹ ^ qorder) *
        Real.exp (-(as * 2 ^ p)) := by
        rw [hrq]
        gcongr
    _ = K₀ * Ks * 5 ^ Ps * c₁⁻¹ ^ qorder * W ^ (Ps + qorder) * δ⁻¹ ^ (Ps + qorder) *
        Real.exp (-(as * 2 ^ p)) := by rw [pow_add, pow_add]; ring

end Hilbert16.MixedLayers
