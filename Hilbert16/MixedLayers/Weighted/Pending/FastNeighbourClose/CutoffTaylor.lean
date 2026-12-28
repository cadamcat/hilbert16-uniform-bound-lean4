import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChart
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
import Hilbert16.MixedLayers.FastBaseUniformBound
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastChargeCutoffTail
import Hilbert16.MixedLayers.Weighted.Pending.FastJetParamAnalytic
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastNaturalStageBall.PolydiscRoom
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.Freeze
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.JointCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
/-!
# Taylor coefficients of neighbouring cutoffs at a band point

Before the bin transition the values of the bins `p` and `p + 1` read the one-sided charts of the cutoffs
`N_p ≤ N_{p+1}`; they differ by the omitted charges, of size `‖D‖^{⌊N_p/ω⌋ - 1}` (`fastChargeTerm_cutoff_tail`). At a
band point where the damping argument `D` is not extracted, the Taylor coefficients in the extracted small arguments of
the difference of a word's values are bounded by `M₀ W^{N₀} δ^{-N₀} (3 ‖D‖)^{⌊N_p/ω⌋ - 1}`: Cauchy estimates in the
extracted slots and in the word shifts on the polydisc of radius `c₂ δ / W` (`fastStageDiff_polydisc_room` at bin
`p + 1`), on which `D` grows by at most the factor `3`. Source: `08-mixed.tex:646–675,1032–1048,1130–1135`.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem nbc_analyticOnNhd_mixedOutputJet_on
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

private theorem nbc_mixedOutputJet_sub_on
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
        nbc_analyticOnNhd_mixedOutputJet_on hU _ (hf.sub hg) rest
      have hG : AnalyticOnNhd ℂ (mixedOutputJet C f rest) U :=
        nbc_analyticOnNhd_mixedOutputJet_on hU f hf rest
      have hH : AnalyticOnNhd ℂ (mixedOutputJet C g rest) U :=
        nbc_analyticOnNhd_mixedOutputJet_on hU g hg rest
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

private theorem nbc_smallTaylorCoeff_sub {p n : ℕ}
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

private theorem nbc_smallTaylorCoeff_congr {p n : ℕ}
    {f g : (Fin p → ℂ) × ComplexSpace n → ℂ} {y : (Fin p → ℂ) × ComplexSpace n}
    (hfg : f =ᶠ[𝓝 y] g) (β : Fin p → ℕ) :
    smallTaylorCoeff f y β = smallTaylorCoeff g y β := by
  unfold smallTaylorCoeff
  rw [(hfg.iteratedFDeriv ℂ (multiIndexList β).length).eq_of_nhds]

private theorem nbc_cutoff_mono (ε : ℝ) (hε : 0 < ε) (p : ℤ) : fastCutoff ε p ≤ fastCutoff ε (p + 1) := by
  unfold fastCutoff
  have h2 : (2 : ℝ) ^ p ≤ (2 : ℝ) ^ (p + 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have h : ε * (2 : ℝ) ^ p ≤ ε * (2 : ℝ) ^ (p + 1) := mul_le_mul_of_nonneg_left h2 hε.le
  have := Nat.floor_le_floor h
  omega

/-- The joint wide room of stage `false` shrinks with the bin: a larger bin has a larger cutoff. -/
private theorem nbc_room_mono {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (p : ℤ) :
    fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false (p + 1) ⊆
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
  intro q hq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hq
  refine ⟨h1, h2, h3, h4, h5, h6, fun hs => ?_, h8⟩
  obtain ⟨hreg, hdom, hpf⟩ := h7 hs
  refine ⟨hreg, ?_, hpf⟩
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hdom
  refine ⟨?_, d2, d3, d4, d5, d6⟩
  have hN : (fastCutoff κ.cutoff p : ℝ) ≤ fastCutoff κ.cutoff (p + 1) := by
    exact_mod_cast nbc_cutoff_mono κ.cutoff κ.cutoff_pos p
  linarith

/-- The values of neighbouring bins before the bin transition differ by the omitted charges: at most
`K (1 + ‖c‖ + δ⁻¹)^P ‖D‖^{⌊N_p/ω⌋ - 1}` on the `3/2` rooms inside the chart domain of the larger cutoff with pole margin
`δ`. Source: `08-mixed.tex:1032–1048,1158–1163`. -/
theorem fastBaseValueAt_cutoff_diff (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) :
    ∃ (K : ℝ) (P : ℕ), 0 ≤ K ∧
      ∀ (p : ℤ) (y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) (pt : MixedCoefficientPoint S)
        (δ : ℝ), 0 < δ → δ ≤ 1 →
        ‖fastAmplitudes pt‖ ≤ 3 / 2 * κ.amplitude →
        ‖pt.2.2.1‖ < 3 / 2 * κ.state →
        (∀ t, t ≠ (fastPoleRatio g (fastExtension D)).inverseSlot → ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
        ((fastPoleRatio g (fastExtension D)).value y, (0 : ℂ), pt.2.2.2) ∈
          mixedFastChartDomain S (fastCutoff κ.cutoff (p + 1)) (fastFiberOrder ν) (2 * κ.parameter) →
        (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ →
          mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value y) z) →
        mixedChartPoleMargin S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value y, 0, pt.2.2.2) δ →
        ‖fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p y pt -
            fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false (p + 1) y pt‖ ≤
          K * (1 + ‖(fastPoleRatio g (fastExtension D)).value y‖ + δ⁻¹) ^ P *
            ‖fastSlotAt g y.1 .shift trivial‖ ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
  classical
  by_cases hν : ∃ j : ℕ, (j : ℝ) = ν
  swap
  · refine ⟨0, 0, le_rfl, ?_⟩
    intro p y pt δ _ _ _ _ _ _ _ _
    simp [fastBaseValueAt, dif_neg hν]
  set r : ℕ := hν.choose with hr_def
  have hrν : (r : ℝ) = ν := hν.choose_spec
  set M : ℕ := fastFiberOrder ν with hM_def
  have hM : 1 ≤ M := le_max_right _ _
  have hrM : r ≤ M := by
    have : ⌈ν⌉₊ = r := by rw [← hrν, Nat.ceil_natCast]
    simp only [hM_def, fastFiberOrder, this]
    exact le_max_left _ _
  set card : ℕ := Fintype.card (FastSlotIndex g) with hcard
  set R : ℝ := (card : ℝ) + 1 with hR_def
  obtain ⟨K, P, hK, htail⟩ := fastChargeTerm_cutoff_tail h Φ M r hM hrM R
  refine ⟨K, P, hK, ?_⟩
  intro p y pt δ hδ hδ1 hampP hstate hslot hdom hpf hmar
  set c : ℂ := (fastPoleRatio g (fastExtension D)).value y with hc
  set N : ℕ := fastCutoff κ.cutoff p with hN_def
  set N' : ℕ := fastCutoff κ.cutoff (p + 1) with hN'_def
  have hN : 1 ≤ N := Nat.le_add_left 1 _
  have hN' : 1 ≤ N' := Nat.le_add_left 1 _
  have hNN' : N ≤ N' := nbc_cutoff_mono κ.cutoff κ.cutoff_pos p
  set Dv : ℂ := fastSlotAt g y.1 .shift trivial with hDv_def
  set LDv : ℂ := fastLDValue g y.1 with hLDv_def
  set q : ℂ := fastSlotAt g y.1 .charge trivial with hq_def
  have hsl := κ.slot_le
  have hsl0 := κ.slot_pos
  have hsmall : ∀ s : FastSlotIndex g, s.1 ≠ .inverse → ‖y.1 (fastSlotEquiv g s)‖ ≤ 1 / 8 := by
    intro s hs'
    have := hslot _ (fastSlotEquiv_ne_inverse g s hs')
    linarith
  have hDv : ‖Dv‖ ≤ 1 / 2 := by have := hsmall ⟨.shift, trivial⟩ (by simp); simp only [hDv_def, fastSlotAt]; linarith
  have hq : ‖q‖ ≤ 1 := by have := hsmall ⟨.charge, trivial⟩ (by simp); simp only [hq_def, fastSlotAt]; linarith
  have hLD : ‖LDv‖ ≤ R := by
    simp only [hLDv_def, fastLDValue]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ s : FastSlotIndex g, ‖(match s.1 with
        | .shiftNode _ => 1
        | .shiftOrdinary => 1
        | _ => 0 : ℂ) * y.1 (fastSlotEquiv g s)‖ ≤ 1 := by
      intro s
      rcases s with ⟨s1, hs1⟩
      cases s1 with
      | shiftNode l =>
        have := hsmall ⟨.shiftNode l, hs1⟩ (by simp)
        simp only [one_mul]; linarith
      | shiftOrdinary =>
        have := hsmall ⟨.shiftOrdinary, hs1⟩ (by simp)
        simp only [one_mul]; linarith
      | _ => simp
    calc ∑ s : FastSlotIndex g, _ ≤ ∑ _s : FastSlotIndex g, (1 : ℝ) := Finset.sum_le_sum fun s _ => hterm s
      _ = (card : ℝ) := by simp [hcard]
      _ ≤ R := by linarith
  have hv1 : ‖pt.2.2.1‖ < Φ.stateRadius := by have := κ.state_le; have := κ.state_pos; linarith
  have hamp' : ‖fastAmplitudes pt‖ ≤ Φ.amplitude / 2 := by
    have := κ.amplitude_le; have := κ.amplitude_pos; linarith
  have hxdom : ((c, (0 : ℂ), pt.2.2.2) : MixedChartParameter S) ∈
      mixedFastChartDomain S N' M (4 * Φ.parameterRadius) := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hdom
    refine ⟨h1, h2, h3, ?_, h5, h6⟩
    have := κ.parameter_le; have := Φ.parameter_positive; linarith
  have hVF : fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p y pt =
      fastChargeTerm S (Φ.chart N M hN hM).graph (Φ.chart N M hN hM).beta
        ((Φ.chart N M hN hM).fiber r) (Φ.chart N M hN hM).inputLog
        (Φ.chart N M hN hM).inputConstant r c Dv LDv q pt := by
    simp only [fastBaseValueAt, dif_pos hν]
    rfl
  have hVF' : fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false (p + 1) y pt =
      fastChargeTerm S (Φ.chart N' M hN' hM).graph (Φ.chart N' M hN' hM).beta
        ((Φ.chart N' M hN' hM).fiber r) (Φ.chart N' M hN' hM).inputLog
        (Φ.chart N' M hN' hM).inputConstant r c Dv LDv q pt := by
    simp only [fastBaseValueAt, dif_pos hν]
    rfl
  rw [hVF, hVF']
  exact htail N N' hN hN' hNN' c Dv LDv q pt δ hδ hδ1 hxdom hmar hpf hamp' hv1 hDv hLD hq

/-- The damping argument after a clock shift of size `‖v‖ ≤ 1 / |ω|` grows by at most the factor `3`. -/
private theorem nbc_shift_slot_le {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1) (ν : ℝ)
    (v : ℂ × ℂ) (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ) (hv : |(fastOmega S : ℝ)| * ‖v‖ ≤ 1) :
    ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v z) .shift trivial‖ ≤
      3 * ‖fastSlotAt g z .shift trivial‖ := by
  have hrw : fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v z) .shift trivial =
      fastSlotAt g z .shift trivial *
        Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v (otherMixedClock 1)) := by
    have hsym : (fastSlotEquiv g).symm (fastSlotEquiv g ⟨.shift, trivial⟩) = ⟨.shift, trivial⟩ :=
      Equiv.symm_apply_apply _ _
    unfold fastSlotAt
    simp only [fastSlotShift, hsym]
  rw [hrw, norm_mul]
  have hcs : ‖fastClockShift v (otherMixedClock 1)‖ ≤ ‖v‖ := by
    unfold fastClockShift
    split_ifs
    · exact norm_fst_le v
    · exact norm_snd_le v
  have he : ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v (otherMixedClock 1))‖ ≤ 3 := by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |(fastOmega S : ℝ)| * ‖fastClockShift v (otherMixedClock 1)‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)).trans hv
    calc Real.exp (|(fastOmega S : ℝ)| * ‖fastClockShift v (otherMixedClock 1)‖) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr h1
      _ ≤ 3 := by have := Real.exp_one_lt_three; linarith
  calc ‖fastSlotAt g z .shift trivial‖ *
        ‖Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v (otherMixedClock 1))‖ ≤
        ‖fastSlotAt g z .shift trivial‖ * 3 := by gcongr
    _ = 3 * ‖fastSlotAt g z .shift trivial‖ := by ring

set_option maxHeartbeats 1600000 in
/-- At a band point with the late slots in the room (slot margin, ratio at least `600 ε 2^p` and at most `W`, pole
margin `δ`, pole-free detuning disk) where the inverse slot and the damping argument are late, the Taylor coefficients
in the early small arguments of the values of the bins `p` and `p + 1` before the bin transition differ by
`M₀ W^{N₀} δ^{-N₀} (3 ‖D‖)^{⌊N_p/ω⌋ - 1}`. Source: `08-mixed.tex:646–675,1032–1048,1130–1135`. -/
theorem fastValue_cutoff_diff_smallTaylorCoeff (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ)
    (word : List (Fin a)) (ν : ℝ)
    (early : Fin (Fintype.card (FastSlotIndex g)) → Prop) [DecidablePred early]
    (hinv : ¬ early (fastPoleRatio g (fastExtension D)).inverseSlot)
    (hshiftLate : ¬ early (fastSlotEquiv g ⟨.shift, trivial⟩)) :
    ∀ β : Fin (Fintype.card (FastSlotIndex g)) → ℕ, (∀ t, β t ≠ 0 → early t) →
    ∃ (M₀ : ℝ) (N₀ : ℕ), 0 ≤ M₀ ∧ ∀ (p : ℤ) (W δ : ℝ), 1 ≤ W → 0 < δ → δ ≤ 1 →
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ (fastChartData A).ordinaryDomain →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ ≤ 5 / 4 * κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ ≤ 5 / 4 * κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ ≤ 5 / 4 * κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 5 / 4 * κ.slot) →
      (fastPoleRatio g (fastExtension D)).Regular y →
      300 * κ.cutoff * (2 : ℝ) ^ (p + 1) ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      240 ≤ ‖(fastPoleRatio g (fastExtension D)).value y‖ →
      -‖(fastPoleRatio g (fastExtension D)).value y‖ / 3 ≤ ((fastPoleRatio g (fastExtension D)).value y).re →
      ‖(fastPoleRatio g (fastExtension D)).value y‖ ≤ W →
      (∀ (μ : MixedFastIndex S) (l : ℤ), l ≠ 0 → l.natAbs ≤ fastFiberOrder ν →
        δ ≤ ‖(mixedChartImbalance S μ : ℂ) + (l : ℂ) * (fastPoleRatio g (fastExtension D)).value y‖) →
      (∀ z : ℂ, ‖z‖ ≤ ‖fastSlotAt g y.1 .shift trivial‖ + δ / (16 * (fastFiberOrder ν : ℝ)) →
        mixedChartPoleFree S (fastFiberOrder ν) ((fastPoleRatio g (fastExtension D)).value y) z) →
      ‖smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p) y β -
          smallTaylorCoeff (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false (p + 1)) y β‖ ≤
        M₀ * W ^ N₀ * δ⁻¹ ^ N₀ *
          (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by
  classical
  let X := (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n
  let Vclock := (ℂ × ℂ) × MixedCoefficientPoint S
  obtain ⟨Ks, Ps, hKs, hcore⟩ := fastBaseValueAt_cutoff_diff h g Φ κ ν
  obtain ⟨c₁, hc₁, hroom⟩ := fastStageDiff_polydisc_room g Φ κ ν
  obtain ⟨K₀, hK₀, hCauchy⟩ := fastTaylorFalse_jointCauchy C word
  set ω : ℝ := (fastOmega S : ℝ) with hω
  set c₂ : ℝ := min c₁ (1 / (1 + |ω|)) with hc₂
  have hc₂0 : 0 < c₂ := lt_min hc₁ (by positivity)
  have hc₂1 : c₂ ≤ c₁ := min_le_left _ _
  have hc₂ω : c₂ ≤ 1 / (1 + |ω|) := min_le_right _ _
  intro β hβ
  set qorder := word.length + ∑ t, β t with hqorder
  refine ⟨K₀ * Ks * 5 ^ Ps * c₂⁻¹ ^ qorder, Ps + qorder, by positivity, ?_⟩
  intro p W δ hW hδ hδ1 y hOrd hunit hAmp hState hParam hSlots hReg hcut hbig hsector hCW hsep hfree
  have hWpos : 0 < W := zero_lt_one.trans_le hW
  set r := c₂ * δ / W with hr_def
  have hr : 0 < r := div_pos (mul_pos hc₂0 hδ) hWpos
  have hr1 : r ≤ c₁ * δ / W := by rw [hr_def]; gcongr
  have hrω : |ω| * r ≤ 1 := by
    have h1 : r ≤ c₂ := by
      rw [hr_def, div_le_iff₀ hWpos]
      calc c₂ * δ ≤ c₂ * 1 := by gcongr
        _ ≤ c₂ * W := by gcongr
    have h2 : |ω| * c₂ ≤ 1 := by
      calc |ω| * c₂ ≤ |ω| * (1 / (1 + |ω|)) := by gcongr
        _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
    calc |ω| * r ≤ |ω| * c₂ := by gcongr
      _ ≤ 1 := h2
  set s : ℕ := ⌊(fastCutoff κ.cutoff p : ℝ) / ω⌋₊ - 1 with hs
  let freeze : X → X := fun x => ((fun t => if early t then x.1 t else y.1 t), x.2)
  have hfreeze_y : freeze y = y := by
    apply Prod.ext
    · funext t
      simp [freeze]
    · rfl
  -- the open set where both values are holomorphic
  let U := fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false (p + 1)
  have hUopen : IsOpen U :=
    fastJointWideRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false (p + 1)
  have hFf : AnalyticOnNhd ℂ (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p q.1 q.2) U :=
    (fastBaseValueAt_analytic_joint g Φ κ ν false p).mono (nbc_room_mono g Φ κ ν p)
  have hFt : AnalyticOnNhd ℂ
      (fun q => fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false (p + 1) q.1 q.2) U :=
    fastBaseValueAt_analytic_joint g Φ κ ν false (p + 1)
  let V : Set (X × Vclock) := {q | q.1.2 ∈ (fastChartData A).ordinaryDomain ∧
    ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
      fastCoefficientPoint (fastChartData A) q.1.2 + q.2.2) ∈ U}
  have hVf := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p hUopen hFf
  have hVt := analyticOnNhd_fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false (p + 1) hUopen hFt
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
    fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false (p + 1) (freeze q.1) q.2
  have hfF : AnalyticOnNhd ℂ fF Vf := fun q hq => (hVf.2 (Ψ q) hq).comp (hΨ q)
  have hfT : AnalyticOnNhd ℂ fT Vf := fun q hq => (hVt.2 (Ψ q) hq).comp (hΨ q)
  let f : X × Vclock → ℂ := fun q => fF q - fT q
  have hf : AnalyticOnNhd ℂ f Vf := hfF.sub hfT
  -- the bound on the polydisc
  set Bnd : ℝ := Ks * (1 + 2 * W + 2 * δ⁻¹) ^ Ps * (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ s with hBnd
  have hboxBound : ∀ x : X, x.2 = y.2 → (∀ t, ‖x.1 t - y.1 t‖ ≤ r) →
      ∀ v : Vclock, ‖v‖ < r → (x, v) ∈ Vf ∧ ‖f (x, v)‖ ≤ Bnd := by
    intro x hxOrd hxSlots v hv
    obtain ⟨hq, hamp', hstate', _hparam', hslot', hdom', hpf', hmar', _hbig', hCW'⟩ :=
      @hroom (p + 1) W δ hW hδ hδ1 y hOrd hunit hAmp hState hParam hSlots hReg hcut hbig hsector hCW hsep hfree
        early _ hinv x hxOrd (fun t => (hxSlots t).trans hr1) v (lt_of_lt_of_le hv hr1)
    have hfr : freeze x = ((fun t => if early t then x.1 t else y.1 t), y.2) := Prod.ext rfl hxOrd
    have hmem : (x, v) ∈ Vf := by
      show (freeze x, v) ∈ V
      rw [hfr]
      exact ⟨hOrd, hq⟩
    refine ⟨hmem, ?_⟩
    have hval := hcore p ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
      (fastCoefficientPoint (fastChartData A) y.2 + v.2) (δ / 2) (by positivity) (by linarith) hamp' hstate'
      hslot' hdom' hpf' hmar'
    have hfx : f (x, v) = fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false p
          ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) -
        fastBaseValueAt g (fastExtension D) Φ κ.cutoff κ.gevrey ν false (p + 1)
          ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)
          (fastCoefficientPoint (fastChartData A) y.2 + v.2) := by
      show fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false p (freeze x) v -
        fastValueShift g (fastChartData A) Φ κ.cutoff κ.gevrey ν false (p + 1) (freeze x) v = _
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
    have hpowX := pow_le_pow_left₀ hX0 hX Ps
    have hv1 : |ω| * ‖v.1‖ ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((norm_fst_le v).trans hv.le) (abs_nonneg _)).trans hrω
    have hD := nbc_shift_slot_le g ν v.1 (fun t => if early t then x.1 t else y.1 t) hv1
    have hDy : fastSlotAt g (fun t => if early t then x.1 t else y.1 t) .shift trivial =
        fastSlotAt g y.1 .shift trivial := by
      unfold fastSlotAt
      simp only [hshiftLate, if_false]
    rw [hDy] at hD
    have hpowD := pow_le_pow_left₀ (norm_nonneg _) hD s
    rw [hBnd]
    have h0 : 0 ≤ ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1
        (fun t => if early t then x.1 t else y.1 t)) .shift trivial‖ ^
          (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by positivity
    calc Ks * (1 + ‖(fastPoleRatio g (fastExtension D)).value
          ((fastSlotShift g (fastOmega S : ℝ) ν v.1 (fun t => if early t then x.1 t else y.1 t)), y.2)‖ +
          (δ / 2)⁻¹) ^ Ps * ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1
            (fun t => if early t then x.1 t else y.1 t)) .shift trivial‖ ^
            (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) ≤
        Ks * (1 + 2 * W + 2 * δ⁻¹) ^ Ps * ‖fastSlotAt g (fastSlotShift g (fastOmega S : ℝ) ν v.1
            (fun t => if early t then x.1 t else y.1 t)) .shift trivial‖ ^
            (⌊(fastCutoff κ.cutoff p : ℝ) / (fastOmega S : ℝ)⌋₊ - 1) := by gcongr
      _ ≤ Ks * (1 + 2 * W + 2 * δ⁻¹) ^ Ps * (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ s := by gcongr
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
  have hValueT : AnalyticAt ℂ (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false (p + 1)) y := by
    have hmap : AnalyticAt ℂ (fun x : X => (x, (0 : Vclock))) y := analyticAt_id.prod analyticAt_const
    exact (hparamT (y, 0) hcenterV').comp (f := fun x : X => (x, (0 : Vclock))) hmap
  have hValueFf : AnalyticAt ℂ (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
      (freeze x)) y := by
    have := hValueF
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  have hValueTf : AnalyticAt ℂ (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false (p + 1)
      (freeze x)) y := by
    have := hValueT
    rw [← hfreeze_y] at this
    exact this.comp (hfreezeAna y)
  have hjet_eq : (fun x : X => mixedOutputJet C (fun v => f (x, v)) word 0) =ᶠ[𝓝 y]
      (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p (freeze x) -
        fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false (p + 1) (freeze x)) := by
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
    exact nbc_mixedOutputJet_sub_on (C := C) hUx (fun v => fF (x, v)) (fun v => fT (x, v)) hFx hTx word 0 hx
  rw [nbc_smallTaylorCoeff_congr hjet_eq β, nbc_smallTaylorCoeff_sub hValueFf hValueTf β] at hcoef
  have hfrF := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early _
    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p) y β hβ hValueF
  have hfrT := @fastTaylorFalse_coeff_freeze (Fintype.card (FastSlotIndex g)) n early _
    (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false (p + 1)) y β hβ hValueT
  change smallTaylorCoeff (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false p
    (freeze x)) y β = _ at hfrF
  change smallTaylorCoeff (fun x => fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν false (p + 1)
    (freeze x)) y β = _ at hfrT
  rw [hfrF, hfrT] at hcoef
  refine hcoef.trans ?_
  -- arithmetic
  have hd1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).mpr hδ1
  have hbase : 1 + 2 * W + 2 * δ⁻¹ ≤ 5 * (W * δ⁻¹) := by nlinarith
  have hpow : (1 + 2 * W + 2 * δ⁻¹) ^ Ps ≤ 5 ^ Ps * W ^ Ps * δ⁻¹ ^ Ps := by
    calc (1 + 2 * W + 2 * δ⁻¹) ^ Ps ≤ (5 * (W * δ⁻¹)) ^ Ps := pow_le_pow_left₀ (by positivity) hbase _
      _ = 5 ^ Ps * W ^ Ps * δ⁻¹ ^ Ps := by rw [mul_pow, mul_pow]; ring
  have hrq : (r ^ qorder)⁻¹ = c₂⁻¹ ^ qorder * W ^ qorder * δ⁻¹ ^ qorder := by
    rw [hr_def, ← inv_pow, inv_div, div_eq_mul_inv, mul_inv, ← mul_pow, ← mul_pow]
    ring
  have hD0 : 0 ≤ (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ s := by positivity
  calc K₀ * Bnd / r ^ qorder = K₀ * Ks * (1 + 2 * W + 2 * δ⁻¹) ^ Ps * (r ^ qorder)⁻¹ *
        (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ s := by rw [hBnd]; ring
    _ ≤ K₀ * Ks * (5 ^ Ps * W ^ Ps * δ⁻¹ ^ Ps) * (c₂⁻¹ ^ qorder * W ^ qorder * δ⁻¹ ^ qorder) *
        (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ s := by
        rw [hrq]
        gcongr
    _ = K₀ * Ks * 5 ^ Ps * c₂⁻¹ ^ qorder * W ^ (Ps + qorder) * δ⁻¹ ^ (Ps + qorder) *
        (3 * ‖fastSlotAt g y.1 .shift trivial‖) ^ s := by rw [pow_add, pow_add]; ring

end Hilbert16.MixedLayers
