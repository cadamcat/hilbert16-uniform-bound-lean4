import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff.Basic
/-!
# Small shifts keep box points in the series region
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/-- The endpoint amplitudes of a sum of coefficient points are the sum of the endpoint amplitudes. -/
private theorem fastShiftRegion_amplitudes_add (p q : MixedCoefficientPoint S) :
    fastAmplitudes (p + q) = fastAmplitudes p + fastAmplitudes q := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [fastAmplitudes]
  · simp [fastAmplitudes]

private theorem fastShiftRegion_amplitudes_norm_le (q : MixedCoefficientPoint S) :
    ‖fastAmplitudes q‖ ≤ ‖q‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg q)).2 ?_
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [fastAmplitudes, Fin.append_left]
    exact (norm_le_pi_norm q.1 j).trans (norm_fst_le q)
  · simp only [fastAmplitudes, Fin.append_right]
    exact (norm_le_pi_norm q.2.1 j).trans
      ((norm_fst_le q.2).trans (norm_snd_le q))

private theorem fastShiftRegion_slot_lt_two {A : PrimitiveFlagMap (.mixed S C) D}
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

/-- Box points with small arguments in the slot radius stay in the series region under all shifts of a fixed small
radius. Source: `08-mixed.tex:664–675,1130–1135`. -/
theorem exists_fastShiftAction_mem_region {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) (r : ℝ) :
    ∃ s₀ ρ₀ : ℝ, 0 < s₀ ∧ 0 < ρ₀ ∧
      ∀ y : (Fin (Fintype.card (FastSlotIndex g)) → ℂ) × ComplexSpace n, (∀ t, ‖y.1 t‖ < s₀) → y.2 ∈ κ.box →
        ∀ v ∈ Metric.ball (0 : (ℂ × ℂ) × MixedCoefficientPoint S) ρ₀,
          fastShiftAction g (fastOmega S : ℝ) r v (y, fastCoefficientPoint (fastChartData A) y.2) ∈
            fastSeriesRegion g κ := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = |fastChargeWeight r| + |(fastOmega S : ℝ)| := ⟨_, rfl⟩
  have hcharge : |fastChargeWeight r| ≤ B := by
    rw [hBdef]
    exact le_add_of_nonneg_right (abs_nonneg _)
  have homega : |(fastOmega S : ℝ)| ≤ B := by
    rw [hBdef]
    exact le_add_of_nonneg_left (abs_nonneg _)
  have hcont : Continuous fun ρ : ℝ => (1 + ρ) * Real.exp (B * ρ) := by fun_prop
  have hev : ∀ᶠ ρ in nhds (0 : ℝ), (1 + ρ) * Real.exp (B * ρ) < 4 / 3 :=
    (hcont.tendsto 0).eventually_lt_const (by norm_num)
  have hI : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ρ ∈ Set.Ioo (0 : ℝ) (min κ.amplitude (min κ.state κ.parameter)) :=
    Ioo_mem_nhdsGT (lt_min κ.amplitude_pos (lt_min κ.state_pos κ.parameter_pos))
  have hev' : ∀ᶠ ρ in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 + ρ) * Real.exp (B * ρ) < 4 / 3 :=
    eventually_nhdsWithin_of_eventually_nhds hev
  obtain ⟨ρ₀, ⟨hρ₀pos, hρ₀c⟩, hρf⟩ := (hI.and hev').exists
  have hρA : ρ₀ < κ.amplitude := lt_of_lt_of_le hρ₀c (min_le_left _ _)
  have hρS : ρ₀ < κ.state := lt_of_lt_of_le hρ₀c ((min_le_right _ _).trans (min_le_left _ _))
  have hρP : ρ₀ < κ.parameter :=
    lt_of_lt_of_le hρ₀c ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨κ.slot, ρ₀, κ.slot_pos, hρ₀pos, ?_⟩
  intro y hy hybox v hv
  have hvn : ‖v‖ < ρ₀ := by simpa using hv
  have hv1 : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have hv2 : ‖v.2‖ ≤ ‖v‖ := norm_snd_le v
  have hv2' : ‖v.2‖ < ρ₀ := lt_of_le_of_lt hv2 hvn
  have hwC : ‖v.2.2.2.1‖ ≤ ‖v.2‖ :=
    ((norm_fst_le v.2.2.2).trans (norm_snd_le v.2.2)).trans (norm_snd_le v.2)
  have hwD : ‖v.2.2.2.2‖ ≤ ‖v.2‖ :=
    ((norm_snd_le v.2.2.2).trans (norm_snd_le v.2.2)).trans (norm_snd_le v.2)
  have hzs : ∀ t, ‖y.1 t‖ ≤ 3 / 2 * κ.slot := fun t => by
    linarith [hy t, κ.slot_pos]
  have hslot := fastShiftRegion_slot_lt_two g Φ κ r ρ₀ B hρ₀pos.le hρf hcharge homega y.1 hzs v.1
    (hv1.trans hvn.le)
  simp only [fastSeriesRegion, fastShiftAction, Set.mem_ofPred_eq]
  refine ⟨hslot, hybox, ?_, ?_, ?_⟩
  · rw [fastShiftRegion_amplitudes_add]
    have h1 := κ.amplitude_cover y.2 hybox
    have h2 := fastShiftRegion_amplitudes_norm_le v.2
    have h3 := norm_add_le (fastAmplitudes (fastCoefficientPoint (fastChartData A) y.2))
      (fastAmplitudes v.2)
    linarith
  · simp only [Prod.fst_add, Prod.snd_add]
    have h1 := κ.state_cover y.2 hybox
    have h3 := norm_add_le ((fastCoefficientPoint (fastChartData A) y.2).2.2.1) v.2.2.2.1
    linarith
  · simp only [Prod.snd_add]
    have key : ∀ a b c : ComplexSpace S.ordinaryDimension, ‖a + b - c‖ ≤ ‖a - c‖ + ‖b‖ := by
      intro a b c
      rw [show a + b - c = (a - c) + b by abel]
      exact norm_add_le _ _
    refine lt_of_le_of_lt (key _ _ _) ?_
    have h1 := κ.parameter_cover y.2 hybox
    linarith

end Hilbert16.MixedLayers
