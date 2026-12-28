import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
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
import Hilbert16.MixedLayers.Weighted.Pending.FastJetCauchy
import Hilbert16.MixedLayers.Weighted.Pending.FastJointWideRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastValueJointAnalytic
import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

set_option maxHeartbeats 1000000

private theorem fastAmplitudes_norm_le (q : MixedCoefficientPoint S) :
    ‖fastAmplitudes q‖ ≤ ‖q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 ?_
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [fastAmplitudes, Fin.append_left]
    exact (norm_le_pi_norm q.1 j).trans (norm_fst_le q)
  · simp only [fastAmplitudes, Fin.append_right]
    exact (norm_le_pi_norm q.2.1 j).trans
      ((norm_fst_le q.2).trans (norm_snd_le q))

private theorem fastSlotShift_norm_lt_two {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν ρ B : ℝ)
    (hρ : 0 ≤ ρ) (hfactor : (1 + ρ) * Real.exp (B * ρ) < 4 / 3)
    (hcharge : |fastChargeWeight ν| ≤ B) (hω : |(fastOmega S : ℝ)| ≤ B)
    (z : Fin (Fintype.card (FastSlotIndex g)) → ℂ)
    (hz : ∀ t, ‖z t‖ ≤ 3 / 2 * κ.slot)
    (v : ℂ × ℂ) (hv : ‖v‖ ≤ ρ) :
    ∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v z t‖ < 2 * κ.slot := by
  have hv₁ : ‖v.1‖ ≤ ρ := (norm_fst_le v).trans hv
  have hv₂ : ‖v.2‖ ≤ ρ := (norm_snd_le v).trans hv
  have hB : 0 ≤ B := (abs_nonneg (fastChargeWeight ν)).trans hcharge
  have hclock (c : Fin 2) : ‖fastClockShift v c‖ ≤ ρ := by
    unfold fastClockShift
    split_ifs with hc
    · simpa [hc] using hv₁
    · simpa [hc] using hv₂
  have hexp (c : ℝ) (hc : |c| ≤ B) (w : ℂ) (hw : ‖w‖ ≤ ρ) :
      ‖Complex.exp (-(c : ℂ) * w)‖ ≤ Real.exp (B * ρ) := by
    calc
      ‖Complex.exp (-(c : ℂ) * w)‖ ≤ Real.exp ‖-(c : ℂ) * w‖ :=
        Complex.norm_exp_le_exp_norm _
      _ = Real.exp (|c| * ‖w‖) := by simp [norm_mul]
      _ ≤ Real.exp (B * ρ) := Real.exp_le_exp.mpr
        (mul_le_mul hc hw (norm_nonneg w) hB)
  have hslotShift : ‖fastSlotAt g z .shift trivial‖ ≤ 3 / 2 * κ.slot := by
    simpa [fastSlotAt] using hz (fastSlotEquiv g ⟨.shift, trivial⟩)
  have hfinal (x : ℝ) (hx : x ≤ 3 / 2 * κ.slot * ((1 + ρ) * Real.exp (B * ρ))) :
      x < 2 * κ.slot := by
    have hp : 3 / 2 * κ.slot * ((1 + ρ) * Real.exp (B * ρ)) <
        3 / 2 * κ.slot * (4 / 3) :=
      mul_lt_mul_of_pos_left hfactor (mul_pos (by norm_num) κ.slot_pos)
    calc
      x ≤ 3 / 2 * κ.slot * ((1 + ρ) * Real.exp (B * ρ)) := hx
      _ < 3 / 2 * κ.slot * (4 / 3) := hp
      _ = 2 * κ.slot := by ring
  have hscale : 0 ≤ 3 / 2 * κ.slot := mul_nonneg (by norm_num) κ.slot_pos.le
  have hgrow : Real.exp (B * ρ) ≤ (1 + ρ) * Real.exp (B * ρ) := by
    have h1 : 1 ≤ 1 + ρ := by linarith
    calc
      Real.exp (B * ρ) = 1 * Real.exp (B * ρ) := by ring
      _ ≤ (1 + ρ) * Real.exp (B * ρ) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  intro t
  unfold fastSlotShift
  cases hs : ((fastSlotEquiv g).symm t).1 with
  | charge =>
      simp only [hs]
      calc
        ‖z t * Complex.exp (-(fastChargeWeight ν : ℂ) * fastClockShift v 1)‖
            ≤ (3 / 2 * κ.slot) * Real.exp (B * ρ) := by
              rw [norm_mul]
              exact mul_le_mul (hz t) (hexp _ hcharge _ (hclock _))
                (norm_nonneg _) hscale
        _ ≤ 3 / 2 * κ.slot * ((1 + ρ) * Real.exp (B * ρ)) := by
              calc
                _ = (3 / 2 * κ.slot) * Real.exp (B * ρ) := by ring
                _ ≤ (3 / 2 * κ.slot) * ((1 + ρ) * Real.exp (B * ρ)) :=
                  mul_le_mul_of_nonneg_left hgrow hscale
        _ < 2 * κ.slot := hfinal _ le_rfl
  | shift =>
      simp only [hs, otherMixedClock]
      calc
        ‖z t * Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
            ≤ (3 / 2 * κ.slot) * Real.exp (B * ρ) := by
              rw [norm_mul]
              exact mul_le_mul (hz t) (hexp _ hω _ (hclock _))
                (norm_nonneg _) hscale
        _ ≤ 3 / 2 * κ.slot * ((1 + ρ) * Real.exp (B * ρ)) := by
              calc
                _ = (3 / 2 * κ.slot) * Real.exp (B * ρ) := by ring
                _ ≤ (3 / 2 * κ.slot) * ((1 + ρ) * Real.exp (B * ρ)) :=
                  mul_le_mul_of_nonneg_left hgrow hscale
        _ < 2 * κ.slot := hfinal _ le_rfl
  | shiftNode l =>
      simp only [hs, otherMixedClock]
      calc
        ‖z t * Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
            ≤ (3 / 2 * κ.slot) * Real.exp (B * ρ) := by
              rw [norm_mul]
              exact mul_le_mul (hz t) (hexp _ hω _ (hclock _))
                (norm_nonneg _) hscale
        _ ≤ 3 / 2 * κ.slot * ((1 + ρ) * Real.exp (B * ρ)) := by
              calc
                _ = (3 / 2 * κ.slot) * Real.exp (B * ρ) := by ring
                _ ≤ (3 / 2 * κ.slot) * ((1 + ρ) * Real.exp (B * ρ)) :=
                  mul_le_mul_of_nonneg_left hgrow hscale
        _ < 2 * κ.slot := hfinal _ le_rfl
  | shiftOrdinary =>
      simp only [hs, otherMixedClock]
      have hinner :
          ‖z t + fastClockShift v 0 * fastSlotAt g z .shift trivial‖ ≤
            3 / 2 * κ.slot * (1 + ρ) := by
        calc
          ‖z t + fastClockShift v 0 * fastSlotAt g z .shift trivial‖ ≤
              ‖z t‖ + ‖fastClockShift v 0‖ * ‖fastSlotAt g z .shift trivial‖ := by
                calc
                  _ ≤ ‖z t‖ + ‖fastClockShift v 0 * fastSlotAt g z .shift trivial‖ := norm_add_le _ _
                  _ = ‖z t‖ + ‖fastClockShift v 0‖ * ‖fastSlotAt g z .shift trivial‖ := by rw [norm_mul]
          _ ≤ 3 / 2 * κ.slot + ρ * (3 / 2 * κ.slot) := by
                exact add_le_add (hz t)
                  (mul_le_mul (hclock 0) hslotShift (norm_nonneg _) hρ)
          _ = 3 / 2 * κ.slot * (1 + ρ) := by ring
      calc
        ‖(z t + fastClockShift v 0 * fastSlotAt g z .shift trivial) *
            Complex.exp (-((fastOmega S : ℝ) : ℂ) * fastClockShift v 0)‖
            ≤ (3 / 2 * κ.slot * (1 + ρ)) * Real.exp (B * ρ) := by
              rw [norm_mul]
              exact mul_le_mul hinner (hexp _ hω _ (hclock _))
                (norm_nonneg _) (mul_nonneg hscale (by linarith))
        _ = 3 / 2 * κ.slot * ((1 + ρ) * Real.exp (B * ρ)) := by ring
        _ < 2 * κ.slot := hfinal _ le_rfl
  | inverse =>
      simp only [hs]
      have hpos : 0 < κ.slot := κ.slot_pos
      have : ‖z t‖ ≤ 3 / 2 * κ.slot := hz t
      linarith
  | thetaNode c l =>
      simp only [hs]
      have hpos : 0 < κ.slot := κ.slot_pos
      have : ‖z t‖ ≤ 3 / 2 * κ.slot := hz t
      linarith
  | thetaOrdinary c =>
      simp only [hs]
      have hlead : ‖fastSlotAt g z (.leadInverse c) trivial‖ ≤ 3 / 2 * κ.slot := by
        simpa [fastSlotAt] using hz (fastSlotEquiv g ⟨.leadInverse c, trivial⟩)
      have hinner : ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial‖ ≤
          3 / 2 * κ.slot * (1 + ρ) := by
        calc
          ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial‖ ≤
              ‖z t‖ + ‖fastClockShift v c‖ * ‖fastSlotAt g z (.leadInverse c) trivial‖ := by
                calc
                  _ ≤ ‖z t‖ + ‖fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial‖ :=
                    norm_add_le _ _
                  _ = ‖z t‖ + ‖fastClockShift v c‖ * ‖fastSlotAt g z (.leadInverse c) trivial‖ := by
                    rw [norm_mul]
          _ ≤ 3 / 2 * κ.slot + ρ * (3 / 2 * κ.slot) := by
                exact add_le_add (hz t)
                  (mul_le_mul (hclock c) hlead (norm_nonneg _) hρ)
          _ = 3 / 2 * κ.slot * (1 + ρ) := by ring
      calc
        ‖z t + fastClockShift v c * fastSlotAt g z (.leadInverse c) trivial‖ ≤
            3 / 2 * κ.slot * (1 + ρ) := hinner
        _ ≤ 3 / 2 * κ.slot * ((1 + ρ) * Real.exp (B * ρ)) := by
              have he : 1 ≤ Real.exp (B * ρ) := by
                have harg : 0 ≤ B * ρ := mul_nonneg hB hρ
                linarith [Real.add_one_le_exp (B * ρ)]
              have hgrow' : 1 + ρ ≤ (1 + ρ) * Real.exp (B * ρ) := by
                calc
                  1 + ρ = (1 + ρ) * 1 := by ring
                  _ ≤ (1 + ρ) * Real.exp (B * ρ) :=
                    mul_le_mul_of_nonneg_left he (by linarith)
              calc
                _ = (3 / 2 * κ.slot) * (1 + ρ) := by ring
                _ ≤ (3 / 2 * κ.slot) * ((1 + ρ) * Real.exp (B * ρ)) :=
                  mul_le_mul_of_nonneg_left hgrow' hscale
        _ < 2 * κ.slot := hfinal _ le_rfl
  | leadInverse c =>
      simp only [hs]
      have hpos : 0 < κ.slot := κ.slot_pos
      have : ‖z t‖ ≤ 3 / 2 * κ.slot := hz t
      linarith

private theorem fastShiftedJointWideRoom_mem {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S)
    (κ : MixedFastConstants g Φ) (ν ρ B : ℝ) (p : ℤ)
    (hρ : 0 ≤ ρ) (hfactor : (1 + ρ) * Real.exp (B * ρ) < 4 / 3)
    (hρAmp : ρ ≤ κ.amplitude / 2) (hρState : ρ ≤ κ.state / 2)
    (hρParam : ρ ≤ κ.parameter / 2)
    (hcharge : |fastChargeWeight ν| ≤ B) (hω : |(fastOmega S : ℝ)| ≤ B)
    {y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n}
    (hyOrd : y.2 ∈ (fastChartData A).ordinaryDomain)
    (hyAmp : ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ < κ.amplitude)
    (hyState : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < κ.state)
    (hyParam : ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 -
      complexify S.parameterCenter‖ < κ.parameter)
    (hySlot : ∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot)
    (hyFloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖)
    (v : (ℂ × ℂ) × MixedCoefficientPoint S) (hv : ‖v‖ ≤ ρ) :
    ((fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2),
      fastCoefficientPoint (fastChartData A) y.2 + v.2) ∈
      fastJointWideRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by
  let Y := fastChartData A
  let E := fastExtension D
  let pt := fastCoefficientPoint Y y.2
  have hvPt : ‖v.2‖ ≤ ρ := (norm_snd_le v).trans hv
  have hvState : ‖v.2.2.2.1‖ ≤ ρ := by
    calc
      ‖v.2.2.2.1‖ ≤ ‖v.2.2.2‖ := norm_fst_le _
      _ ≤ ‖v.2.2‖ := norm_snd_le _
      _ ≤ ‖v.2‖ := norm_snd_le _
      _ ≤ ρ := hvPt
  have hvParam : ‖v.2.2.2.2‖ ≤ ρ := by
    calc
      ‖v.2.2.2.2‖ ≤ ‖v.2.2.2‖ := norm_snd_le _
      _ ≤ ‖v.2.2‖ := norm_snd_le _
      _ ≤ ‖v.2‖ := norm_snd_le _
      _ ≤ ρ := hvPt
  have hampAdd : fastAmplitudes (pt + v.2) = fastAmplitudes pt + fastAmplitudes v.2 := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [fastAmplitudes, Fin.append_left]
    · simp [fastAmplitudes, Fin.append_right]
  have hAmpDelta : ‖fastAmplitudes v.2‖ ≤ ρ :=
    (fastAmplitudes_norm_le v.2).trans hvPt
  have hampShift : ‖fastAmplitudes (pt + v.2)‖ < 2 * κ.amplitude := by
    rw [hampAdd]
    calc
      ‖fastAmplitudes pt + fastAmplitudes v.2‖ ≤
          ‖fastAmplitudes pt‖ + ‖fastAmplitudes v.2‖ := norm_add_le _ _
      _ ≤ ‖fastAmplitudes pt‖ + ρ := add_le_add le_rfl hAmpDelta
      _ < 2 * κ.amplitude := by
        nlinarith [hyAmp, hρAmp, κ.amplitude_pos]
  have hstateShift : ‖(pt + v.2).2.2.1‖ < 2 * κ.state := by
    change ‖pt.2.2.1 + v.2.2.2.1‖ < 2 * κ.state
    calc
      ‖pt.2.2.1 + v.2.2.2.1‖ ≤ ‖pt.2.2.1‖ + ‖v.2.2.2.1‖ := norm_add_le _ _
      _ ≤ ‖pt.2.2.1‖ + ρ := add_le_add le_rfl hvState
      _ < 2 * κ.state := by
        nlinarith [hyState, hρState, κ.state_pos]
  have hparamShift : ‖(pt + v.2).2.2.2 - complexify S.parameterCenter‖ <
      2 * κ.parameter := by
    change ‖pt.2.2.2 + v.2.2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter
    have hrewrite : pt.2.2.2 + v.2.2.2.2 - complexify S.parameterCenter =
        (pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2 := by abel
    rw [hrewrite]
    calc
      ‖(pt.2.2.2 - complexify S.parameterCenter) + v.2.2.2.2‖ ≤
          ‖pt.2.2.2 - complexify S.parameterCenter‖ + ‖v.2.2.2.2‖ := norm_add_le _ _
      _ ≤ ‖pt.2.2.2 - complexify S.parameterCenter‖ + ρ := add_le_add le_rfl hvParam
      _ < 2 * κ.parameter := by
        nlinarith [hyParam, hρParam, κ.parameter_pos]
  have hslots : ∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t‖ < 2 * κ.slot :=
    fastSlotShift_norm_lt_two g Φ κ ν ρ B hρ hfactor hcharge hω y.1 hySlot v.1
      ((norm_fst_le v).trans hv)
  have hslotsLE : ∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t‖ ≤ 2 * κ.slot :=
    fun t => (hslots t).le
  obtain ⟨hnum, _hden⟩ := fastPoleRatio_corrections_small g Φ κ E
    (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1) hslotsLE y.2
  have hnumNe : 1 + ∑ t, (fastPoleRatio g E).numerator t y.2 *
      fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t ≠ 0 := by
    intro hzero
    have htri : (1 : ℝ) ≤ ‖1 + ∑ t, (fastPoleRatio g E).numerator t y.2 *
        fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t‖ +
        ‖∑ t, (fastPoleRatio g E).numerator t y.2 *
          fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t‖ := by
      have heq : (1 : ℂ) = (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 *
          fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t) -
          (∑ t, (fastPoleRatio g E).numerator t y.2 *
            fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t) := by ring
      calc
        (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
        _ = ‖(1 + ∑ t, (fastPoleRatio g E).numerator t y.2 *
            fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t) -
            (∑ t, (fastPoleRatio g E).numerator t y.2 *
              fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t)‖ := congrArg norm heq
        _ ≤ _ := norm_sub_le _ _
    rw [hzero] at htri
    simp only [zero_add, norm_zero] at htri
    have hcontrad : (1 : ℝ) ≤ 1 / 4 := htri.trans hnum
    norm_num at hcontrad
  have hunitNe : g.ratioUnit E y.2 ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hyFloor
    have hpos : 0 < 2048 * κ.cutoff := mul_pos (by norm_num) κ.cutoff_pos
    linarith
  have hdenomNe : g.ratioUnit E y.2 *
      (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 *
        fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t) ≠ 0 :=
    mul_ne_zero hunitNe hnumNe
  change y.2 ∈ Y.ordinaryDomain ∧ ‖fastAmplitudes (pt + v.2)‖ < 2 * κ.amplitude ∧
    ‖(pt + v.2).2.2.1‖ < 2 * κ.state ∧
    ‖(pt + v.2).2.2.2 - complexify S.parameterCenter‖ < 2 * κ.parameter ∧
    (∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t‖ < 2 * κ.slot) ∧
    g.ratioUnit E y.2 * (1 + ∑ t, (fastPoleRatio g E).numerator t y.2 *
      fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t) ≠ 0 ∧
    (true = false → _) ∧ 2048 * κ.cutoff < ‖g.ratioUnit E y.2‖
  exact ⟨hyOrd, hampShift, hstateShift, hparamShift, hslots, hdenomNe, by simp, hyFloor⟩

/-- For a fixed charge and bin after the bin transition, the word jet of the presentation value is bounded on the points
whose coefficient point lies in the room radii, whose small arguments lie in the `3/2` slot polydisc and whose ratio
unit clears the room's floor. Source: `08-mixed.tex:664–675,1073–1137,1175–1183`. -/
theorem fastValue_true_bounded {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) (ν : ℝ) (p : ℤ) :
    ∃ M : ℝ, ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n,
      y.2 ∈ (fastChartData A).ordinaryDomain →
      ‖fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2)‖ < κ.amplitude →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.1‖ < κ.state →
      ‖(fastCoefficientPoint (fastChartData A) y.2).2.2.2 - complexify S.parameterCenter‖ < κ.parameter →
      (∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot) →
      2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) y.2‖ →
      ‖fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν true p y‖ ≤ M := by
  let B : ℝ := max |fastChargeWeight ν| |(fastOmega S : ℝ)|
  let ρ : ℝ := min (min (κ.amplitude / 2) (κ.state / 2))
    (min (κ.parameter / 2) (min (1 / 2) (Real.log (4 / 3) / (2 * (B + 1)))))
  have hB : 0 ≤ B := by
    dsimp [B]
    exact (abs_nonneg _).trans (le_max_left _ _)
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hden : 0 < 2 * (B + 1) := mul_pos (by norm_num) (by linarith)
  have hρAmpPos : 0 < κ.amplitude / 2 := div_pos κ.amplitude_pos (by norm_num)
  have hρStatePos : 0 < κ.state / 2 := div_pos κ.state_pos (by norm_num)
  have hρParamPos : 0 < κ.parameter / 2 := div_pos κ.parameter_pos (by norm_num)
  have hρpos : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (lt_min hρAmpPos hρStatePos)
      (lt_min hρParamPos (lt_min (by norm_num) (div_pos hlog hden)) )
  have hρnonneg : 0 ≤ ρ := hρpos.le
  have hρAmp : ρ ≤ κ.amplitude / 2 := by
    dsimp [ρ]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hρState : ρ ≤ κ.state / 2 := by
    dsimp [ρ]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hρParam : ρ ≤ κ.parameter / 2 := by
    dsimp [ρ]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hρhalf : ρ ≤ 1 / 2 := by
    dsimp [ρ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρle1 : ρ ≤ 1 := by linarith
  have hρlog : ρ ≤ Real.log (4 / 3) / (2 * (B + 1)) := by
    dsimp [ρ]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hscaled : (B + 1) * ρ ≤ Real.log (4 / 3) / 2 := by
    have hprod : ρ * (2 * (B + 1)) ≤ Real.log (4 / 3) :=
      (le_div_iff₀ hden).mp hρlog
    nlinarith [hprod]
  have hsmallExp : Real.exp ((B + 1) * ρ) < 4 / 3 := by
    have harg : (B + 1) * ρ < Real.log (4 / 3) := by linarith
    calc
      Real.exp ((B + 1) * ρ) < Real.exp (Real.log (4 / 3)) := Real.exp_lt_exp.mpr harg
      _ = 4 / 3 := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]
  have hρexp : 1 + ρ ≤ Real.exp ρ := by
    linarith [Real.add_one_le_exp ρ]
  have hfactor : (1 + ρ) * Real.exp (B * ρ) < 4 / 3 := by
    calc
      (1 + ρ) * Real.exp (B * ρ) ≤ Real.exp ρ * Real.exp (B * ρ) :=
        mul_le_mul_of_nonneg_right hρexp (Real.exp_nonneg _)
      _ = Real.exp ((B + 1) * ρ) := by rw [← Real.exp_add]; congr 1 <;> ring
      _ < 4 / 3 := hsmallExp
  have hcharge : |fastChargeWeight ν| ≤ B := by dsimp [B]; exact le_max_left _ _
  have hω : |(fastOmega S : ℝ)| ≤ B := by dsimp [B]; exact le_max_right _ _
  obtain ⟨M_b, hM_b⟩ := fastBaseValueAt_true_bounded g Φ κ ν p
  obtain ⟨K₀, hK₀, hJet⟩ := norm_mixedOutputJet_le C word
  refine ⟨K₀ * M_b / ρ ^ word.length, ?_⟩
  intro y hyOrd hyAmp hyState hyParam hySlot hyFloor
  let Y := fastChartData A
  let E := fastExtension D
  let U := fastJointWideRoom g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  have hUopen : IsOpen U := fastJointWideRoom_isOpen g Y Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p
  have hF : AnalyticOnNhd ℂ
      (fun q => fastBaseValueAt g E Φ κ.cutoff κ.gevrey ν true p q.1 q.2) U :=
    fastBaseValueAt_analytic_joint g Φ κ ν true p
  obtain ⟨hVopen, hVanalytic⟩ :=
    analyticOnNhd_fastValueShift g Y Φ κ.cutoff κ.gevrey ν true p hUopen hF
  have hShiftAnalytic :
      AnalyticOnNhd ℂ (fun v : (ℂ × ℂ) × MixedCoefficientPoint S =>
        fastValueShift g Y Φ κ.cutoff κ.gevrey ν true p y v) (Metric.ball 0 ρ) := by
    intro v hv
    have hvnorm : ‖v‖ ≤ ρ := by
      have : dist v 0 < ρ := Metric.mem_ball.mp hv
      simpa only [dist_zero_right] using this.le
    have hroom := fastShiftedJointWideRoom_mem g Φ κ ν ρ B p hρnonneg hfactor
      hρAmp hρState hρParam hcharge hω hyOrd hyAmp hyState hyParam hySlot hyFloor v hvnorm
    have hV : (y, v) ∈ {q : ((Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n) ×
        ((ℂ × ℂ) × MixedCoefficientPoint S) |
        q.1.2 ∈ Y.ordinaryDomain ∧
          ((fastSlotShift g (fastOmega S : ℝ) ν q.2.1 q.1.1, q.1.2),
            fastCoefficientPoint Y q.1.2 + q.2.2) ∈ U} := by
      change y.2 ∈ Y.ordinaryDomain ∧
        ((fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2),
          fastCoefficientPoint Y y.2 + v.2) ∈ U
      exact ⟨hyOrd, hroom⟩
    have ha := hVanalytic (y, v) hV
    have hmap : AnalyticAt ℂ
        (fun w : (ℂ × ℂ) × MixedCoefficientPoint S => (y, w)) v :=
      analyticAt_const.prod analyticAt_id
    exact ha.comp hmap
  have hShiftBound : ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ,
      ‖fastValueShift g Y Φ κ.cutoff κ.gevrey ν true p y v‖ ≤ M_b := by
    intro v hv
    have hvnorm : ‖v‖ ≤ ρ := by
      have : dist v 0 < ρ := Metric.mem_ball.mp hv
      simpa only [dist_zero_right] using this.le
    have hroom := fastShiftedJointWideRoom_mem g Φ κ ν ρ B p hρnonneg hfactor
      hρAmp hρState hρParam hcharge hω hyOrd hyAmp hyState hyParam hySlot hyFloor v hvnorm
    have hAmp' : ‖fastAmplitudes (fastCoefficientPoint Y y.2 + v.2)‖ ≤ 2 * κ.amplitude :=
      (hroom.2.1).le
    have hState' : ‖(fastCoefficientPoint Y y.2 + v.2).2.2.1‖ < 2 * κ.state :=
      hroom.2.2.1
    have hParam' : ‖(fastCoefficientPoint Y y.2 + v.2).2.2.2 -
        complexify S.parameterCenter‖ < 2 * κ.parameter := hroom.2.2.2.1
    have hSlots' : ∀ t, ‖fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1 t‖ < 2 * κ.slot :=
      hroom.2.2.2.2.1
    have hFloor' : 2048 * κ.cutoff < ‖g.ratioUnit E y.2‖ := hroom.2.2.2.2.2.2.2
    change ‖fastBaseValueAt g E Φ κ.cutoff κ.gevrey ν true p
      (fastSlotShift g (fastOmega S : ℝ) ν v.1 y.1, y.2)
      (fastCoefficientPoint Y y.2 + v.2)‖ ≤ M_b
    exact hM_b _ _ hAmp' hState' hParam' hSlots' hFloor'
  have hJetBound := hJet (fun v => fastValueShift g Y Φ κ.cutoff κ.gevrey ν true p y v)
    ρ M_b hρpos hShiftAnalytic hShiftBound
  calc
    ‖fastValue g Y Φ word κ.cutoff κ.gevrey ν true p y‖ =
        ‖mixedOutputJet C (fun v => fastValueShift g Y Φ κ.cutoff κ.gevrey ν true p y v)
          word 0‖ := rfl
    _ ≤ K₀ * M_b / ρ ^ word.length := hJetBound

end Hilbert16.MixedLayers
