import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastBall
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.FastValueAnalytic
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.Bins
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.FastPresentation
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.Pending.FastLateArgumentMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastNumeratorSmall
import Hilbert16.MixedLayers.Weighted.Pending.FastPointMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleInverseFirst
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleMargin
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioNormAt
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioRelativeMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomOpen
import Hilbert16.MixedLayers.Weighted.Pending.FastRoomSubWide
import Hilbert16.MixedLayers.Weighted.Pending.FastTaylorFalse.RatioMotion
import Hilbert16.MixedLayers.Weighted.Pending.FastUnitLowerBall
import Hilbert16.MixedLayers.Weighted.PoleDefs
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagTransition
/-! # Room margins after dispersing the current arguments -/

noncomputable section
namespace Hilbert16.MixedLayers
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

set_option maxHeartbeats 3200000

private theorem child_fastBin_cutoff_margin {ε cn cz : ℝ} {p : ℤ} (hε : 0 < ε)
    (h1 : 3 / 5 * (4096 * ε) * (2 : ℝ) ^ (p - 2) ≤ cn) (h2 : 200 ≤ cn) (hz : cn - 1 / 16 ≤ cz) :
    96 * ((fastCutoff ε p : ℝ) + 1) ≤ cz := by
  have hp2 : (2 : ℝ) ^ (p - 2) = (2 : ℝ) ^ p / 4 := by
    rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  have hpp : 0 < (2 : ℝ) ^ p := zpow_pos (by norm_num) _
  simp only [fastCutoff, Nat.cast_add, Nat.cast_one]
  rcases lt_or_ge (ε * (2 : ℝ) ^ p) 1 with hlt | hge
  · rw [Nat.floor_eq_zero.mpr hlt]; push_cast; linarith
  · have hfl : (⌊ε * (2 : ℝ) ^ p⌋₊ : ℝ) ≤ ε * (2 : ℝ) ^ p := Nat.floor_le (by positivity)
    rw [hp2] at h1
    nlinarith

private theorem child_fastBin_frac_mul_le (c A : ℝ) (hc : 0 ≤ c) (hA : 0 ≤ A) : c / (A + 1) * A ≤ c := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

private theorem child_fastBin_true_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j : ℕ)
    (x : ComplexSpace (n + k))
    (hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius))
    (harg : ∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
      ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ κ.slot / 2) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν true p := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  have hr := κ.slot_pos
  have hslot : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ κ.slot / 2 := by
    intro t
    by_cases he : B.Early j t
    · have h0 : (B.pointAt j x).1 t = 0 := by simp [FlagPresentation.pointAt, he]
      rw [h0, norm_zero]; positivity
    · have h1 : (B.pointAt j x).1 t = B.argument t x := by simp [FlagPresentation.pointAt, he]
      rw [h1]; exact harg t he
  have hsmall := (fastPoleRatio_corrections_small g Φ κ (fastExtension D) (B.pointAt j x).1
    (fun t => by linarith [hslot t]) (complexOrdinaryPart x)).1
  have hxb2 : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) hxb
  obtain ⟨hamp, hst, hpar⟩ := κ.ball_cover (complexOrdinaryPart x) hxb2
  have hunitLow := fastRatioUnit_lower_ball g Φ κ (complexOrdinaryPart x) (Metric.ball_subset_closedBall hxb)
  have hfloor : 2048 * κ.cutoff < ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
    fastRatioUnit_room_floor κ hunitLow
  have hunit : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfloor
    linarith [κ.cutoff_pos]
  have hne : g.ratioUnit (fastExtension D) (complexOrdinaryPart x) *
      (1 + ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t) ≠ 0 := by
    refine mul_ne_zero hunit ?_
    intro h0
    have h1 : ∑ t, (fastPoleRatio g (fastExtension D)).numerator t (complexOrdinaryPart x) *
        (B.pointAt j x).1 t = -1 := by linear_combination h0
    rw [h1, norm_neg, norm_one] at hsmall
    norm_num at hsmall
  exact ⟨hxo, hamp, hst, hpar, fun t => lt_of_le_of_lt (hslot t) (by linarith), hne, (fun h => by cases h),
    hfloor⟩

private theorem child_fastBin_false_room {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (ν : ℝ) (hν : 0 ≤ ν) (p : ℤ) (j : ℕ)
    (hjk : j ≤ g.retirementNode.val) (x : ComplexSpace (n + k)) (δ : ℝ) (hδ : 0 < δ)
    (hxo : complexOrdinaryPart x ∈ (fastChartData A).ordinaryDomain)
    (hxb : complexOrdinaryPart x ∈ Metric.ball (fun i => (b i : ℂ)) (3 / 2 * κ.radius))
    (hbin : binModulus (fastExtension D) g.ratioNode x ∈ binRange p)
    (harg : ∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t →
      ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x‖ ≤ κ.slot / 2)
    (hC200 : 200 ≤ ‖(fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖)
    (hsec : -(5 / 16 * ‖(fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)‖) ≤
      ((fastPoleRatio g (fastExtension D)).value
        ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)).re)
    (hsep : (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value
      ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x)) δ)
    (hdet : ‖fastSlotAt g ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x).1
      .shift trivial‖ ≤ δ / (8 * (fastFiberOrder ν : ℝ))) :
    (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x ∈
      fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν false p := by
  classical
  set B := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hB
  set Q := fastPoleRatio g (fastExtension D) with hQ
  set c : ℂ := Q.value (B.pointAt j x) with hc
  have hr := κ.slot_pos
  have hT := child_fastBin_true_room g Φ κ ν hν p j x hxo hxb harg
  simp only [fastPresRoom, Set.mem_setOf_eq] at hT
  obtain ⟨hOrd, hAmp, hState, hParam, hSlots, hnum, -, hfloor⟩ := hT
  have hslot2 : ∀ t, ‖(B.pointAt j x).1 t‖ ≤ 2 * κ.slot := fun t => (hSlots t).le.trans (by linarith)
  obtain ⟨hReg, hlow, -⟩ := fastRatio_norm_bounds_at g Φ κ ν hν j hjk x hslot2
  have hcLower : 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2) ≤ ‖c‖ := by
    have hunit := fastRatioUnit_lower_ball g Φ κ (complexOrdinaryPart x) (Metric.ball_subset_closedBall hxb)
    have hu : 4096 * κ.cutoff ≤ ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ :=
      κ.cutoff_small.trans hunit
    have hZ : (2 : ℝ) ^ (p - 2) ≤ ‖flagScales (fastExtension D) x g.ratioNode‖ := hbin.1
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (p - 2) := (zpow_pos (by norm_num) _).le
    calc 3 / 5 * (4096 * κ.cutoff) * (2 : ℝ) ^ (p - 2)
        ≤ 3 / 5 * ‖g.ratioUnit (fastExtension D) (complexOrdinaryPart x)‖ *
            ‖flagScales (fastExtension D) x g.ratioNode‖ := by
          gcongr
      _ ≤ ‖c‖ := hlow
  have hcut : 96 * ((fastCutoff κ.cutoff p : ℝ) + 1) ≤ ‖c‖ :=
    child_fastBin_cutoff_margin κ.cutoff_pos hcLower hC200 (by linarith)
  have hcutpos : (0 : ℝ) < (fastCutoff κ.cutoff p : ℝ) + 1 := by positivity
  have hmarg := fastPoleMargin_of_separated S ν c δ hsep
  have hMf1 : 1 ≤ fastFiberOrder ν := le_max_right _ _
  have hMfpos : (0 : ℝ) < fastFiberOrder ν := by exact_mod_cast (show 0 < fastFiberOrder ν by omega)
  have hfree : ∀ z : ℂ, ‖z‖ ≤ 2 * ‖fastSlotAt g (B.pointAt j x).1 .shift trivial‖ →
      mixedChartPoleFree S (fastFiberOrder ν) c z := by
    intro z hz μ l hl hlM h0
    have hm := hmarg μ l hl hlM
    have hLM : (l.natAbs : ℝ) ≤ fastFiberOrder ν := by exact_mod_cast hlM
    have hnl : ‖(l : ℂ)‖ = (l.natAbs : ℝ) := by
      rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
      simp
    have hrw : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c - 0) = (l : ℂ) * z := by
      linear_combination h0
    rw [hrw, norm_mul, hnl] at hm
    have hz' : ‖z‖ ≤ δ / (4 * (fastFiberOrder ν : ℝ)) := by
      have h2 : 2 * (δ / (8 * (fastFiberOrder ν : ℝ))) = δ / (4 * (fastFiberOrder ν : ℝ)) := by
        field_simp; ring
      linarith
    have hprod : (l.natAbs : ℝ) * ‖z‖ ≤ (fastFiberOrder ν : ℝ) * (δ / (4 * (fastFiberOrder ν : ℝ))) :=
      mul_le_mul hLM hz' (norm_nonneg _) (by positivity)
    have hMδ : (fastFiberOrder ν : ℝ) * (δ / (4 * (fastFiberOrder ν : ℝ))) = δ / 4 := by field_simp
    linarith
  have hfree0 : mixedChartPoleFree S (fastFiberOrder ν) c 0 :=
    hfree 0 (by rw [norm_zero]; positivity)
  have hcpos : 0 < ‖c‖ := by linarith
  refine ⟨hOrd, hAmp, hState, hParam, hSlots, hnum, fun _ => ⟨hReg, ?_, hfree⟩, hfloor⟩
  refine ⟨by linarith, ?_, by simp, ?_, hfree0, hfree0⟩
  · have : -‖c‖ / 2 < -(5 / 16 * ‖c‖) := by linarith
    exact lt_of_lt_of_le this hsec
  · exact lt_of_lt_of_le hParam (by linarith [κ.parameter_pos])


set_option maxHeartbeats 8000000 in
theorem fastBinChildBall_core (h : S.damped = true) {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (Φ : MixedFastChartLibrary S) (κ : MixedFastConstants g Φ) (word : List (Fin a)) :
    let pres := fun (ν : ℝ) (hν : 0 ≤ ν) (st : Bool) (p : ℤ) =>
      (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).withRoomValue
        (fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
        (fastPresRoom_isOpen g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p)
        (fastValue g (fastChartData A) Φ word κ.cutoff κ.gevrey ν st p)
        (AnalyticOnNhd.mono (fastValue_analytic_wide g Φ κ word ν st p)
          (fastPresRoom_sub_wide g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν st p));
    ∀ (ν : ℝ) (hν : 0 ≤ ν) (j : ℕ) (hj : j < m),
      (g.leadingNode 1).val < j → j < g.retirementNode.val + 1 →
      ∃ (Np : ℕ) (ρ C₀ ε₀ e₀ : ℝ), 0 < ρ ∧ ρ ≤ 1 ∧ 1 ≤ C₀ ∧ 0 < ε₀ ∧ 0 < e₀ ∧
        ∀ (p : ℤ), ∀ (x₀ : ComplexSpace (n + k)) (W delta : ℝ), 1 ≤ W → 0 < delta → delta ≤ 1 →
            x₀ ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain j →
            complexOrdinaryPart x₀ ∈ κ.box →
            (∀ l : Fin m, j ≤ l.val → ‖flagScales (fastExtension D) x₀ l‖ ≤ W) →
            (j ≤ g.ratioNode.val → (fastPoleRatio g (fastExtension D)).Regular ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀) ∧
              poleRatioSector (1 / 256) ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)) ∧
              (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)) delta ∧
              ‖(fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)‖ ≤ W ∧
              ∃ delta' : ℝ, 0 < delta' ∧
              (fastPoleLattices S ν).Separated ((fastPoleRatio g (fastExtension D)).value ((fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).pointAt j x₀)) delta' ∧
              fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x₀ ≤ e₀ * delta') →
            (∀ t, ¬ (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Early j t → ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x₀‖ ≤ e₀) →
            (∀ t, (fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).Current j t → ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).argument t x₀‖ ≤ ρ * (delta / W) ^ Np / 4) →
            (∀ t, ‖(fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν).shifted (j + 1) t x₀‖ ≤ W) →
            ∀ x ∈ Metric.ball x₀ (poleCauchyRadius m Np C₀ ε₀ 0 W 0 delta),
            binModulus (fastExtension D) g.ratioNode x ∈ binRange p →
            x ∈ (pres ν hν (bandStage g.ratioNode j) p).extractDomain (j + 1) := by
  classical
  dsimp only []
  intro ν hν j hj hlead hret
  set P := fastBasePres g (fastChartData A) (fastOmega_pos S) ν hν with hP
  set Q := fastPoleRatio g (fastExtension D) with hQ
  obtain ⟨Ca, _Ka, _κa, _ca, hCa, _hKa, _hκa, _hca, hmotA⟩ := fastPoint_motion g Φ κ ν hν
  obtain ⟨Cb, κ₄, hCb, hκ₄, hmotB⟩ := fastLateArgument_relative_motion g Φ κ ν hν
  obtain ⟨Cc, κ₅, ε₁, hCc, hκ₅, hε₁, hmotC⟩ := fastRatio_relative_motion g Φ κ ν hν
  have hslot := κ.slot_pos
  set Mf : ℝ := (fastFiberOrder ν : ℝ) with hMf
  have hMf1 : (1 : ℝ) ≤ Mf := by
    show (1 : ℝ) ≤ (fastFiberOrder ν : ℝ)
    exact_mod_cast (le_max_right _ _ : 1 ≤ fastFiberOrder ν)
  have hMf0 : 0 < Mf := lt_of_lt_of_le one_pos hMf1
  set card : ℝ := (P.count : ℝ) with hcard
  have hcard0 : 0 ≤ card := Nat.cast_nonneg _
  set e₀ : ℝ := min (κ.slot / 4) (1 / (64 * Mf)) with he₀
  have he₀pos : 0 < e₀ := lt_min (by positivity) (by positivity)
  have he₀slot : e₀ ≤ κ.slot / 4 := min_le_left _ _
  set K4 : ℝ := κ₄ * card * e₀ with hK4
  have hK40 : 0 ≤ K4 := by positivity
  let Np₁ : ℕ := 1
  let ρ₁ : ℝ := min 1 (κ.slot / (64 * Mf))
  have hρ₁ : 0 < ρ₁ := lt_min one_pos (by positivity)
  have hρ₁1 : ρ₁ ≤ 1 := min_le_left _ _
  have hρ₁slot : ρ₁ ≤ κ.slot / (64 * Mf) := min_le_right _ _
  set Np : ℕ := Np₁ + 1 with hNp
  set ρ : ℝ := min (ρ₁ / (8 * 4 ^ Np₁)) (1 / (8 * Mf)) with hρdef
  have hρpos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρa : ρ ≤ ρ₁ / (8 * 4 ^ Np₁) := min_le_left _ _
  have hρb : ρ ≤ 1 / (8 * Mf) := min_le_right _ _
  have h4pow : (1 : ℝ) ≤ 4 ^ Np₁ := one_le_pow₀ (by norm_num)
  have hρρ₁ : ρ ≤ ρ₁ := hρa.trans (div_le_self hρ₁.le (by nlinarith))
  have hρ1 : ρ ≤ 1 := hρρ₁.trans hρ₁1
  set C₀ : ℝ := max (max Ca Cb) Cc with hC₀
  have hC₀1 : 1 ≤ C₀ := le_trans hCa (le_trans (le_max_left _ _) (le_max_left _ _))
  have hCaC : Ca ≤ C₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCbC : Cb ≤ C₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCcC : Cc ≤ C₀ := le_max_right _ _
  set a2 : ℝ := (κ.slot / 4) / (K4 + 1) with ha2
  set a3 : ℝ := (ρ₁ / (8 * 4 ^ Np₁)) / (K4 + 1) with ha3
  set a5 : ℝ := (1 / 64) / (κ₅ + 1) with ha5
  set a6 : ℝ := (1 / (2 * Mf)) / (κ₅ + 1) with ha6
  set a7 : ℝ := (1 / (64 * Mf)) / (K4 + 1) with ha7
  set ε₀ : ℝ := min (min 1 ε₁) (min a2 (min a3 (min a5 (min a6 a7)))) with hε₀
  have hε₀pos : 0 < ε₀ := by
    refine lt_min (lt_min one_pos hε₁) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hε₀1 : ε₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₀ε₁ : ε₀ ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hε₀a2 : ε₀ ≤ a2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₀a3 : ε₀ ≤ a3 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₀a5 : ε₀ ≤ a5 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hε₀a6 : ε₀ ≤ a6 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hε₀a7 : ε₀ ≤ a7 := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  -- the products that the motions need
  have hK2 : ε₀ * K4 ≤ κ.slot / 4 :=
    (mul_le_mul_of_nonneg_right hε₀a2 hK40).trans (child_fastBin_frac_mul_le _ _ (by positivity) hK40)
  have hK3 : ε₀ * K4 ≤ ρ₁ / (8 * 4 ^ Np₁) :=
    (mul_le_mul_of_nonneg_right hε₀a3 hK40).trans (child_fastBin_frac_mul_le _ _ (by positivity) hK40)
  have hK5 : ε₀ * κ₅ ≤ 1 / 64 :=
    (mul_le_mul_of_nonneg_right hε₀a5 hκ₅).trans (child_fastBin_frac_mul_le _ _ (by positivity) hκ₅)
  have hK6 : ε₀ * κ₅ ≤ 1 / (2 * Mf) :=
    (mul_le_mul_of_nonneg_right hε₀a6 hκ₅).trans (child_fastBin_frac_mul_le _ _ (by positivity) hκ₅)
  have hK7 : ε₀ * K4 ≤ 1 / (64 * Mf) :=
    (mul_le_mul_of_nonneg_right hε₀a7 hK40).trans (child_fastBin_frac_mul_le _ _ (by positivity) hK40)
  refine ⟨Np, ρ, C₀, ε₀, e₀, hρpos, hρ1, hC₀1, hε₀pos, he₀pos, ?_⟩
  intro p x₀ W δ hW hδ hδ1 hx₀ hbox hsc hpole hlate hcur hshift x hx hbin
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  have hx₀b : complexOrdinaryPart x₀ ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius :=
    Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_inner hbox)
  -- the scale of the ball
  set ε : ℝ := ε₀ * δ ^ Np / (C₀ * W) ^ Np with hεdef
  have hCW : 1 ≤ C₀ * W := one_le_mul_of_one_le_of_one_le hC₀1 hW
  have hεpos : 0 < ε := by positivity
  set τ : ℝ := (δ / W) ^ Np with hτ
  have hδW0 : 0 < δ / W := div_pos hδ hW0
  have hδW1 : δ / W ≤ 1 := (div_le_one hW0).mpr (hδ1.trans hW)
  have hτδW : τ ≤ δ / W := pow_le_of_le_one hδW0.le hδW1 (by omega)
  have hτW : τ * W ≤ δ := by
    calc τ * W ≤ δ / W * W := mul_le_mul_of_nonneg_right hτδW hW0.le
      _ = δ := by field_simp
  have hτδ : τ ≤ δ := hτδW.trans (div_le_self hδ.le hW)
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := hτδ.trans hδ1
  have hτ₁ : τ ≤ (δ / W) ^ Np₁ := pow_le_pow_of_le_one hδW0.le hδW1 (by omega)
  have hετ : ε ≤ ε₀ * τ := by
    rw [hεdef, hτ, div_pow, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε₀pos.le
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hW0.le (le_mul_of_one_le_left hW0.le hC₀1) _)
  have hεε₀ : ε ≤ ε₀ := hετ.trans (mul_le_of_le_one_right hε₀pos.le hτ1)
  have hε1 : ε ≤ 1 := hεε₀.trans hε₀1
  have hclose0 : ‖x - x₀‖ < ε / (C₀ * W) ^ (m + 1) := by
    have hd : dist x x₀ < poleCauchyRadius m Np C₀ ε₀ 0 W 0 δ := hx
    rw [dist_eq_norm] at hd
    have hr : poleCauchyRadius m Np C₀ ε₀ 0 W 0 δ = ε / (C₀ * W) ^ (m + 1) := by
      simp only [poleCauchyRadius, mul_zero, neg_zero, Real.exp_zero, mul_one]
      rw [hεdef, div_div, ← pow_add]
      congr 2
      ring
    rwa [hr] at hd
  have hclose : ∀ C' : ℝ, 1 ≤ C' → C' ≤ C₀ → ‖x - x₀‖ < ε / (C' * W) ^ (m + 1) := by
    intro C' hC' hC'C
    refine lt_of_lt_of_le hclose0 ?_
    exact div_le_div_of_nonneg_left hεpos.le (pow_pos (by nlinarith) _)
      (pow_le_pow_left₀ (by nlinarith) (mul_le_mul_of_nonneg_right hC'C hW0.le) _)
  -- the ordinary part
  have hscRe : ∀ l : Fin m, j ≤ l.val → |(flagScales (fastExtension D) x₀ l).re| ≤ W :=
    fun l hl => (Complex.abs_re_le_norm _).trans (hsc l hl)
  obtain ⟨hxo, hxb, -⟩ := hmotA j W W ε hW hW0.le hεpos hε1 x₀ x hx₀b hsc hscRe (hclose Ca hCa hCaC)
  -- the late arguments
  have hlateSum : ∑ t', (if P.Early j t' then 0 else ‖P.argument t' x₀‖) ≤ card * e₀ := by
    calc ∑ t', (if P.Early j t' then 0 else ‖P.argument t' x₀‖) ≤ ∑ _t' : Fin P.count, e₀ := by
          refine Finset.sum_le_sum fun t' _ => ?_
          split_ifs with ht'
          · exact he₀pos.le
          · exact hlate t' ht'
      _ = card * e₀ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmoveB : ∀ t, ¬ P.Early j t → ‖P.argument t x - P.argument t x₀‖ ≤ ε₀ * τ * K4 := by
    intro t ht
    calc ‖P.argument t x - P.argument t x₀‖
        ≤ ε * κ₄ * ∑ t', (if P.Early j t' then 0 else ‖P.argument t' x₀‖) :=
          hmotB j W ε hW hεpos hε1 x₀ x hx₀b hsc (hclose Cb hCb hCbC) t ht
      _ ≤ ε * κ₄ * (card * e₀) := by gcongr
      _ = ε * K4 := by rw [hK4]; ring
      _ ≤ ε₀ * τ * K4 := mul_le_mul_of_nonneg_right hετ hK40
  have hmoveB' : ε₀ * τ * K4 ≤ κ.slot / 4 := by
    calc ε₀ * τ * K4 = (ε₀ * K4) * τ := by ring
      _ ≤ (κ.slot / 4) * 1 := mul_le_mul hK2 hτ1 hτ0 (by positivity)
      _ = κ.slot / 4 := mul_one _
  have hargx : ∀ t, ¬ P.Early j t → ‖P.argument t x‖ ≤ κ.slot / 2 := by
    intro t ht
    have h1 := norm_le_norm_add_norm_sub' (P.argument t x) (P.argument t x₀)
    have h2 := hmoveB t ht
    have h3 := hlate t ht
    linarith
  -- the current arguments at the ball point
  have hcurx : ∀ t, P.Current j t → ‖P.argument t x‖ ≤ ρ₁ * (δ / 2 / (2 * W)) ^ Np₁ / 4 := by
    intro t ht
    have hnot : ¬ P.Early j t := (by unfold FlagPresentation.Early FlagPresentation.Current at *; omega)
    have h1 := norm_le_norm_add_norm_sub' (P.argument t x) (P.argument t x₀)
    have h2 := hmoveB t hnot
    have h3 := hcur t ht
    have hrw : δ / 2 / (2 * W) = (δ / W) / 4 := by field_simp; ring
    rw [hrw, div_pow]
    set τ₁ : ℝ := (δ / W) ^ Np₁ with hτ₁def
    have hτ₁0 : 0 ≤ τ₁ := by positivity
    have hA : ρ * τ / 4 ≤ ρ₁ / (8 * 4 ^ Np₁) * τ₁ / 4 := by gcongr
    have hB : ε₀ * τ * K4 ≤ ρ₁ / (8 * 4 ^ Np₁) * τ₁ := by
      calc ε₀ * τ * K4 = (ε₀ * K4) * τ := by ring
        _ ≤ ρ₁ / (8 * 4 ^ Np₁) * τ₁ := mul_le_mul hK3 hτ₁ hτ0 (by positivity)
    have hC : ρ₁ / (8 * 4 ^ Np₁) * τ₁ / 4 + ρ₁ / (8 * 4 ^ Np₁) * τ₁ ≤ ρ₁ * (τ₁ / 4 ^ Np₁) / 4 := by
      have h4 : (0 : ℝ) < 4 ^ Np₁ := by positivity
      set u : ℝ := ρ₁ * τ₁ / 4 ^ Np₁ with hu
      have hu0 : 0 ≤ u := by positivity
      have e1 : ρ₁ / (8 * 4 ^ Np₁) * τ₁ / 4 + ρ₁ / (8 * 4 ^ Np₁) * τ₁ = (5 / 32) * u := by
        rw [hu]; field_simp; ring
      have e2 : ρ₁ * (τ₁ / 4 ^ Np₁) / 4 = (1 / 4) * u := by
        rw [hu]; field_simp
      rw [e1, e2]
      nlinarith
    linarith
  -- the retained ratio at the ball point
  have hpolex5 : j ≤ g.ratioNode.val →
      240 ≤ ‖Q.value (P.pointAt j x)‖ ∧
      -(9 / 32 * ‖Q.value (P.pointAt j x)‖) ≤ (Q.value (P.pointAt j x)).re ∧
      (fastPoleLattices S ν).Separated (Q.value (P.pointAt j x)) (δ / 2) ∧
      ‖Q.value (P.pointAt j x)‖ ≤ 2 * W ∧
      ∀ δ₁ : ℝ, δ ≤ δ₁ → (fastPoleLattices S ν).Separated (Q.value (P.pointAt j x₀)) δ₁ →
        (fastPoleLattices S ν).Separated (Q.value (P.pointAt j x)) (δ₁ / 2) := by
    intro hjk
    obtain ⟨-, hsec₀, hsep₀, hCW₀, -⟩ := hpole hjk
    have h256 := norm_ge_of_poleRatioSector hsec₀
    have hq4 := quarter_sector_of_poleRatioSector hsec₀
    have hslot₀ : ∀ t, ‖(P.pointAt j x₀).1 t‖ ≤ κ.slot := by
      intro t
      by_cases he : P.Early j t
      · have h0 : (P.pointAt j x₀).1 t = 0 := by simp [FlagPresentation.pointAt, he]
        rw [h0, norm_zero]; exact hslot.le
      · have h1 : (P.pointAt j x₀).1 t = P.argument t x₀ := by simp [FlagPresentation.pointAt, he]
        rw [h1]; linarith [hlate t he]
    have hΔ := hmotC j W ε (by omega) hW hεpos (hεε₀.trans hε₀ε₁) x₀ x hbox hsc hslot₀ (hclose Cc hCc hCcC)
    set c₀ := Q.value (P.pointAt j x₀) with hc₀
    set c := Q.value (P.pointAt j x) with hc
    have hεκ : ε * κ₅ ≤ 1 / 64 := (mul_le_mul_of_nonneg_right hεε₀ hκ₅).trans hK5
    have hΔ1 : ‖c - c₀‖ ≤ ‖c₀‖ / 64 := by
      calc ‖c - c₀‖ ≤ ε * κ₅ * ‖c₀‖ := hΔ
        _ ≤ 1 / 64 * ‖c₀‖ := mul_le_mul_of_nonneg_right hεκ (norm_nonneg _)
        _ = ‖c₀‖ / 64 := by ring
    have hΔ2 : Mf * ‖c - c₀‖ ≤ δ / 2 := by
      have hεκW : ε * κ₅ * ‖c₀‖ ≤ ε₀ * κ₅ * δ := by
        calc ε * κ₅ * ‖c₀‖ ≤ ε₀ * τ * κ₅ * W :=
              mul_le_mul (mul_le_mul_of_nonneg_right hετ hκ₅) hCW₀ (norm_nonneg _) (by positivity)
          _ = ε₀ * κ₅ * (τ * W) := by ring
          _ ≤ ε₀ * κ₅ * δ := mul_le_mul_of_nonneg_left hτW (by positivity)
      calc Mf * ‖c - c₀‖ ≤ Mf * (ε₀ * κ₅ * δ) := mul_le_mul_of_nonneg_left (hΔ.trans hεκW) hMf0.le
        _ = (ε₀ * κ₅) * Mf * δ := by ring
        _ ≤ (1 / (2 * Mf)) * Mf * δ := by gcongr
        _ = δ / 2 := by field_simp
    have hcn : ‖c₀‖ - ‖c₀‖ / 64 ≤ ‖c‖ := by
      have := norm_sub_norm_le c₀ c
      rw [norm_sub_rev] at this
      linarith
    have hcn' : ‖c‖ ≤ ‖c₀‖ + ‖c₀‖ / 64 := by
      have := norm_sub_norm_le c c₀
      linarith
    have hre : c₀.re - ‖c - c₀‖ ≤ c.re := by
      have h1 := Complex.abs_re_le_norm (c - c₀)
      rw [Complex.sub_re] at h1
      have h2 := neg_abs_le (c.re - c₀.re)
      linarith
    have htransfer : ∀ δ₁ : ℝ, δ ≤ δ₁ → (fastPoleLattices S ν).Separated c₀ δ₁ →
        (fastPoleLattices S ν).Separated c (δ₁ / 2) := by
      intro δ₁ hδ₁ hsep₁ i q
      have h0 := hsep₁ i q
      have hmul : ((fastPoleLattices S ν).multiple i) ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (fastFiberOrder ν : ℝ)
        have : i.val + 1 ≤ fastFiberOrder ν := i.isLt
        exact_mod_cast this
      have hmul0 : 0 ≤ (fastPoleLattices S ν).multiple i := ((fastPoleLattices S ν).multiple_positive i).le
      set Lq : ℂ := (((fastPoleLattices S ν).offset i + (fastPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((fastPoleLattices S ν).multiple i : ℂ)
      have hdecomp : mu * c₀ - Lq = (mu * c - Lq) - mu * (c - c₀) := by ring
      have htri := norm_sub_le (mu * c - Lq) (mu * (c - c₀))
      rw [← hdecomp] at htri
      have hmn : ‖mu * (c - c₀)‖ ≤ δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0]
        exact (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans hΔ2
      linarith
    refine ⟨by linarith, ?_, ?_, by linarith, htransfer⟩
    · nlinarith [norm_nonneg c₀]
    · intro i q
      have h0 := hsep₀ i q
      have hmul : ((fastPoleLattices S ν).multiple i) ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (fastFiberOrder ν : ℝ)
        have : i.val + 1 ≤ fastFiberOrder ν := i.isLt
        exact_mod_cast this
      have hmul0 : 0 ≤ (fastPoleLattices S ν).multiple i := ((fastPoleLattices S ν).multiple_positive i).le
      set Lq : ℂ := (((fastPoleLattices S ν).offset i + (fastPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((fastPoleLattices S ν).multiple i : ℂ)
      have hdecomp : mu * c₀ - Lq = (mu * c - Lq) - mu * (c - c₀) := by ring
      have htri := norm_sub_le (mu * c - Lq) (mu * (c - c₀))
      rw [← hdecomp] at htri
      have hmn : ‖mu * (c - c₀)‖ ≤ δ / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0]
        exact (mul_le_mul_of_nonneg_right hmul (norm_nonneg _)).trans hΔ2
      linarith
  refine ⟨hxo, ?_⟩
  show P.pointAt (j + 1) x ∈ fastPresRoom g (fastChartData A) Φ κ.cutoff κ.slot κ.amplitude κ.state κ.parameter ν
    (bandStage g.ratioNode j) p
  have harg1 : ∀ t, ¬ P.Early (j + 1) t → ‖P.argument t x‖ ≤ κ.slot / 2 := by
    intro t ht
    apply hargx t
    unfold FlagPresentation.Early at *
    omega
  by_cases hratio : g.ratioNode.val < j
  · have hband : bandStage g.ratioNode j = true := by
      simpa [bandStage, decide_eq_true_iff] using hratio
    rw [hband]
    exact child_fastBin_true_room g Φ κ ν hν p (j + 1) x hxo hxb harg1
  · have hjk : j ≤ g.ratioNode.val := Nat.le_of_not_lt hratio
    have hband : bandStage g.ratioNode j = false := by
      simp only [bandStage]
      exact decide_eq_false hratio
    rw [hband]
    have hjret : j + 1 ≤ g.retirementNode.val := by
      have := g.ratio_lt_retirement
      omega
    have hslots (i : ℕ) (hi : j ≤ i) : ∀ t, ‖(P.pointAt i x).1 t‖ ≤ 2 * κ.slot := by
      intro t
      by_cases ht : P.Early i t
      · simp [FlagPresentation.pointAt, ht]; positivity
      · have hnot : ¬ P.Early j t := by unfold FlagPresentation.Early at *; omega
        have h := hargx t hnot
        simpa only [FlagPresentation.pointAt, ht, if_false] using h.trans (by linarith)
    have hinv (i : ℕ) (hi : i ≤ g.retirementNode.val) :
        (P.pointAt i x).1 Q.inverseSlot = P.argument Q.inverseSlot x := by
      have hfirst := fastPreChart_pole_inverse_first g ν hν
      have hnot : ¬ P.Early i Q.inverseSlot := by
        unfold FlagPresentation.Early
        dsimp [P, Q]
        omega
      simp [FlagPresentation.pointAt, hnot]
    have hreg := (fastRatio_norm_bounds_at g Φ κ ν hν j (by omega) x (hslots j le_rfl)).1
    have hmotion := fastTaylorFalse_ratio_motion g Φ κ (P.pointAt j x).1 (P.pointAt (j + 1) x).1
      (complexOrdinaryPart x) (hslots j le_rfl) (hslots (j + 1) (by omega))
      ((hinv (j + 1) hjret).trans (hinv j (by omega)).symm) hreg
    have hslotsDiff : ‖(P.pointAt (j + 1) x).1 - (P.pointAt j x).1‖ ≤ ρ₁ * (δ / W) / 16 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun t => ?_
      by_cases he : P.Early j t
      · have he1 : P.Early (j + 1) t := by unfold FlagPresentation.Early at *; omega
        simp [FlagPresentation.pointAt, he, he1]; positivity
      · by_cases he1 : P.Early (j + 1) t
        · have hcurrent : P.Current j t := by
            unfold FlagPresentation.Early FlagPresentation.Current at *
            omega
          have hh := hcurx t hcurrent
          simp only [Pi.sub_apply, FlagPresentation.pointAt, he, he1, if_true, if_false, zero_sub, norm_neg]
          calc ‖P.argument t x‖ ≤ ρ₁ * (δ / 2 / (2 * W)) ^ Np₁ / 4 := hh
            _ = ρ₁ * (δ / W) / 16 := by dsimp [Np₁]; field_simp; ring
        · simp [FlagPresentation.pointAt, he, he1]; positivity
    let c := Q.value (P.pointAt j x)
    let c1 := Q.value (P.pointAt (j + 1) x)
    obtain ⟨h240, hsecx, hsepx, hnormx, htrans⟩ := hpolex5 hjk
    have hmove : ‖c1 - c‖ ≤ δ / (128 * Mf) := by
      calc ‖c1 - c‖ ≤ ‖c‖ * ‖(P.pointAt (j + 1) x).1 - (P.pointAt j x).1‖ / κ.slot := hmotion.2
        _ ≤ (2 * W) * (ρ₁ * (δ / W) / 16) / κ.slot :=
          div_le_div_of_nonneg_right (mul_le_mul hnormx hslotsDiff (norm_nonneg _) (by positivity)) hslot.le
        _ = ρ₁ * δ / (8 * κ.slot) := by field_simp; ring
        _ ≤ (κ.slot / (64 * Mf)) * δ / (8 * κ.slot) := by gcongr
        _ = δ / (512 * Mf) := by field_simp; ring
        _ ≤ δ / (128 * Mf) :=
          div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)
    have hmove1 : ‖c1 - c‖ ≤ 1 / 128 := by
      have : δ / (128 * Mf) ≤ 1 / 128 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact hmove.trans this
    have hnormLow : ‖c‖ - ‖c1 - c‖ ≤ ‖c1‖ := by
      have := norm_sub_norm_le c c1
      rw [norm_sub_rev] at this
      linarith
    have hre : c.re - ‖c1 - c‖ ≤ c1.re := by
      have hh := Complex.abs_re_le_norm (c1 - c)
      rw [Complex.sub_re] at hh
      linarith [neg_abs_le (c1.re - c.re)]
    have h200 : 200 ≤ ‖c1‖ := by linarith
    have hsec1 : -(5 / 16 * ‖c1‖) ≤ c1.re := by
      change -(9 / 32 * ‖c‖) ≤ c.re at hsecx
      change 240 ≤ ‖c‖ at h240
      linarith
    obtain ⟨-, -, hsep₀, -, δ', hδ'pos, hsep', hdet'⟩ := hpole hjk
    set δ'' : ℝ := max δ δ' with hδ''
    have hδδ'' : δ ≤ δ'' := le_max_left _ _
    have hδ'δ'' : δ' ≤ δ'' := le_max_right _ _
    have hδ''pos : 0 < δ'' := lt_of_lt_of_le hδ hδδ''
    have hsep'' : (fastPoleLattices S ν).Separated (Q.value (P.pointAt j x₀)) δ'' := by
      rcases le_total δ δ' with hle | hle
      · rw [hδ'', max_eq_right hle]; exact hsep'
      · rw [hδ'', max_eq_left hle]; exact hsep₀
    have hsepx'' := htrans δ'' hδδ'' hsep''
    set tD : Fin P.count := fastSlotEquiv g ⟨FastSlot.shift, trivial⟩ with htD
    have hDx : ‖fastSlotAt g (P.pointAt j x).1 .shift trivial‖ ≤ δ'' / 4 / (8 * Mf) := by
      have hgoal : δ'' / 4 / (8 * Mf) = δ'' / (32 * Mf) := by field_simp; ring
      rw [hgoal]
      show ‖(P.pointAt j x).1 tD‖ ≤ δ'' / (32 * Mf)
      have hmot : ε₀ * τ * K4 ≤ δ'' / (64 * Mf) := by
        calc ε₀ * τ * K4 = (ε₀ * K4) * τ := by ring
          _ ≤ 1 / (64 * Mf) * δ := mul_le_mul hK7 hτδ hτ0 (by positivity)
          _ ≤ 1 / (64 * Mf) * δ'' := mul_le_mul_of_nonneg_left hδδ'' (by positivity)
          _ = δ'' / (64 * Mf) := by ring
      have hhalf : δ'' / (64 * Mf) + δ'' / (64 * Mf) = δ'' / (32 * Mf) := by field_simp; ring
      by_cases hE : P.Early j tD
      · have h0 : (P.pointAt j x).1 tD = 0 := by simp [FlagPresentation.pointAt, hE]
        rw [h0, norm_zero]; positivity
      · have h1 : (P.pointAt j x).1 tD = P.argument tD x := by simp [FlagPresentation.pointAt, hE]
        rw [h1]
        have hm := hmoveB tD hE
        have htri := norm_le_norm_add_norm_sub' (P.argument tD x) (P.argument tD x₀)
        have hD₀ : ‖P.argument tD x₀‖ ≤ δ'' / (64 * Mf) := by
          have h1₀ : (P.pointAt j x₀).1 tD = P.argument tD x₀ := by simp [FlagPresentation.pointAt, hE]
          have hdetEq : fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x₀ = ‖P.argument tD x₀‖ := by
            show ‖(P.pointAt j x₀).1 tD‖ = _
            rw [h1₀]
          rw [← hdetEq]
          calc fastDetuning g (fastChartData A) (fastOmega_pos S) ν hν j x₀ ≤ e₀ * δ' := hdet'
            _ ≤ 1 / (64 * Mf) * δ'' :=
                mul_le_mul (min_le_right _ _) hδ'δ'' hδ'pos.le (by positivity)
            _ = δ'' / (64 * Mf) := by ring
        linarith
    have hsep1 : (fastPoleLattices S ν).Separated c1 (δ'' / 4) := by
      intro i q
      have h0 := hsepx'' i q
      have hmul : (fastPoleLattices S ν).multiple i ≤ Mf := by
        show (i.val : ℝ) + 1 ≤ (fastFiberOrder ν : ℝ)
        exact_mod_cast (show i.val + 1 ≤ fastFiberOrder ν from i.isLt)
      have hmul0 := ((fastPoleLattices S ν).multiple_positive i).le
      have hΔ : (fastPoleLattices S ν).multiple i * ‖c1 - c‖ ≤ δ'' / 4 := by
        calc _ ≤ Mf * (δ / (128 * Mf)) := mul_le_mul hmul hmove (norm_nonneg _) hMf0.le
          _ = δ / 128 := by field_simp
          _ ≤ δ'' / 4 := by linarith
      set Lq : ℂ := (((fastPoleLattices S ν).offset i + (fastPoleLattices S ν).period i * q : ℝ) : ℂ)
      set mu : ℂ := ((fastPoleLattices S ν).multiple i : ℂ)
      have hid : mu * c - Lq = (mu * c1 - Lq) - mu * (c1 - c) := by ring
      have ht := norm_sub_le (mu * c1 - Lq) (mu * (c1 - c))
      rw [← hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmul0] at ht
      linarith
    have hD1 : ‖fastSlotAt g (P.pointAt (j + 1) x).1 .shift trivial‖ ≤ δ'' / 4 / (8 * Mf) := by
      set tD : Fin P.count := fastSlotEquiv g ⟨FastSlot.shift, trivial⟩
      change ‖(P.pointAt (j + 1) x).1 tD‖ ≤ _
      by_cases he : P.Early (j + 1) tD
      · simp [FlagPresentation.pointAt, he]; positivity
      · have hnot : ¬ P.Early j tD := by unfold FlagPresentation.Early at *; omega
        have hsame : (P.pointAt (j + 1) x).1 tD = (P.pointAt j x).1 tD := by
          simp [FlagPresentation.pointAt, he, hnot]
        rw [hsame]
        exact hDx
    exact child_fastBin_false_room g Φ κ ν hν p (j + 1) hjret x (δ'' / 4) (by positivity)
      hxo hxb hbin harg1 h200 hsec1 hsep1 hD1

end Hilbert16.MixedLayers
