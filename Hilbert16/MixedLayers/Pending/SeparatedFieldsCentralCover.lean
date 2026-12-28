import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedLibraryBounds
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientBox
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.MixedLayers.ComparablePassage
import Hilbert16.MixedLayers.ComparablePresentation
import Hilbert16.MixedLayers.Pending.TreeCountable
import Hilbert16.MixedLayers.Rooms
import Hilbert16.MixedLayers.SeparatedChart
import Hilbert16.MixedLayers.SeparatedPresentation
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.OneRateLayers.Pending.ClockSectorBounds
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {G : MixedTreeCoefficients S} {c₀ : ℝ} {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

private theorem complexOrdinaryPart_input {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (z : ℂ) :
    complexOrdinaryPart (T.input z) = T.ordinary.value z := by
  funext j
  simp [complexOrdinaryPart, PacketTest.input, Fin.append_left]

private theorem mixedCoefficientBox_mono {S : MixedSpec} {A I P : ℝ}
    (hA : 0 < A) (hI : 0 < I) (hP : 0 < P)
    {x : MixedCoefficientPoint S} (hx : x ∈ mixedCoefficientBox S A I P) :
    x ∈ mixedCoefficientBox S (5 / 4 * A) (5 / 4 * I) (5 / 4 * P) := by
  rcases hx with ⟨h1, h2, h3, h4⟩
  refine ⟨h1.trans_le ?_, h2.trans_le ?_, h3.trans_le ?_, h4.trans_le ?_⟩ <;> linarith

end MixedSeparatedChart

/-- A complex clock whose real part is at least a fixed multiple of `e^x / (1 + x)^p` (less a constant),
and whose modulus is at most a constant times `e^x` (plus a constant), lies in the clock sector for all
large `x`. Private copy of `clockSector_of_bounds`, with the same statement. -/
private theorem clockSector_of_bounds_local (a b K threshold slope : ℝ) (p : ℕ) (ha : 0 < a) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ x : ℝ, T₀ ≤ x → ∀ q : ℂ,
      a * Real.exp x / (1 + x) ^ p - K ≤ q.re → ‖q‖ ≤ b * Real.exp x + K →
        q ∈ clockSector threshold slope := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |b| + |K| + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.log B := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = |slope| := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = |threshold| := ⟨_, rfl⟩
  obtain ⟨Dd, hDd⟩ : ∃ Dd : ℝ, Dd = ((p + 2).factorial : ℝ) * 2 ^ p := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = |K| + s * (c + 1) + t + 2 := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hB]
    linarith [abs_nonneg b, abs_nonneg K]
  have hB0 : 0 < B := by linarith
  have hc0 : 0 ≤ c := by
    rw [hc]
    exact Real.log_nonneg hB1
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact abs_nonneg _
  have ht0 : 0 ≤ t := by
    rw [ht]
    exact abs_nonneg _
  have hthr : threshold ≤ t := by
    rw [ht]
    exact le_abs_self _
  have hDd0 : 0 < Dd := by
    rw [hDd]
    positivity
  -- polynomial lower bound of the ratio `e^x / (1 + x)^p` for `x ≥ 1`
  have key : ∀ x : ℝ, 1 ≤ x → a * x ^ 2 / Dd ≤ a * Real.exp x / (1 + x) ^ p := by
    intro x hx
    have hx0 : 0 ≤ x := by linarith
    have hpos : 0 < (1 + x) ^ p := pow_pos (by linarith) p
    have hfact : (0 : ℝ) < ((p + 2).factorial : ℝ) := by positivity
    have h1 : x ^ (p + 2) / ((p + 2).factorial : ℝ) ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x hx0 (p + 2)
    have h3 : x ^ (p + 2) ≤ Real.exp x * ((p + 2).factorial : ℝ) := (div_le_iff₀ hfact).mp h1
    have h2 : (1 + x) ^ p ≤ 2 ^ p * x ^ p := by
      calc (1 + x) ^ p ≤ (2 * x) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
        _ = 2 ^ p * x ^ p := mul_pow 2 x p
    have h4 : x ^ 2 * (1 + x) ^ p ≤ 2 ^ p * x ^ (p + 2) := by
      calc x ^ 2 * (1 + x) ^ p ≤ x ^ 2 * (2 ^ p * x ^ p) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 ^ p * x ^ (p + 2) := by ring
    have h5 : x ^ 2 * (1 + x) ^ p ≤ Real.exp x * Dd := by
      calc x ^ 2 * (1 + x) ^ p ≤ 2 ^ p * x ^ (p + 2) := h4
        _ ≤ 2 ^ p * (Real.exp x * ((p + 2).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = Real.exp x * Dd := by rw [hDd]; ring
    rw [div_le_div_iff₀ hDd0 hpos]
    calc a * x ^ 2 * (1 + x) ^ p = a * (x ^ 2 * (1 + x) ^ p) := by ring
      _ ≤ a * (Real.exp x * Dd) := mul_le_mul_of_nonneg_left h5 ha.le
      _ = a * Real.exp x * Dd := by ring
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = M * Dd / a := ⟨_, rfl⟩
  have ha' : a ≠ 0 := ha.ne'
  have haN : a * N = M * Dd := by
    rw [hN]
    field_simp
  refine ⟨max 1 N, le_trans zero_le_one (le_max_left _ _), ?_⟩
  intro x hx q hq hqn
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxN : N ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 ≤ x := by linarith
  have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have hexp0 : 0 < Real.exp x := Real.exp_pos x
  have hMDx : M * Dd ≤ a * x := by
    have h := mul_le_mul_of_nonneg_left hxN ha.le
    rw [haN] at h
    exact h
  have hxM : x * M ≤ a * x ^ 2 / Dd := by
    rw [le_div_iff₀ hDd0]
    nlinarith [mul_le_mul_of_nonneg_left hMDx hx0]
  have hsx0 : 0 ≤ s * (x + c) := mul_nonneg hs0 (by linarith)
  have hR : K + s * (x + c) + t + 2 ≤ a * Real.exp x / (1 + x) ^ p := by
    have h1 := key x hx1
    have hK := le_abs_self K
    have hc' := le_abs_self c
    have h2 : K + s * (x + c) + t + 2 ≤ x * M := by
      rw [hM]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (abs_nonneg K),
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hx1) hs0) hc0,
        mul_nonneg (sub_nonneg.mpr hx1) ht0, mul_nonneg hs0 hc0]
    linarith
  have hqre : s * (x + c) + t + 2 ≤ q.re := by linarith
  have hq2 : 2 ≤ q.re := by linarith
  have hqnorm1 : 1 ≤ ‖q‖ := by linarith [Complex.re_le_norm q]
  have hqnorm_pos : 0 < ‖q‖ := by linarith
  have hqnorm_le : ‖q‖ ≤ B * Real.exp x := by
    have h1 : b * Real.exp x ≤ |b| * Real.exp x :=
      mul_le_mul_of_nonneg_right (le_abs_self b) hexp0.le
    have h2 : K ≤ |K| * Real.exp x :=
      le_trans (le_abs_self K) (le_mul_of_one_le_right (abs_nonneg K) hexp1)
    have h3 : B * Real.exp x = |b| * Real.exp x + |K| * Real.exp x + Real.exp x := by
      rw [hB]
      ring
    linarith
  have hlogq : Real.log ‖q‖ ≤ x + c := by
    have h := Real.log_le_log hqnorm_pos hqnorm_le
    rw [Real.log_mul hB0.ne' hexp0.ne', Real.log_exp, ← hc] at h
    linarith
  have hlog0 : 0 ≤ Real.log ‖q‖ := Real.log_nonneg hqnorm1
  have hslope : slope * Real.log ‖q‖ ≤ s * (x + c) := by
    rcases le_total 0 slope with hsl | hsl
    · rw [hs, abs_of_nonneg hsl]
      exact mul_le_mul_of_nonneg_left hlogq hsl
    · rw [hs, abs_of_nonpos hsl]
      have h0 : slope * Real.log ‖q‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hsl hlog0
      have h1 : 0 ≤ -slope * (x + c) := mul_nonneg (by linarith) (by linarith)
      linarith
  show threshold < q.re ∧ slope * Real.log ‖q‖ < q.re
  refine ⟨?_, ?_⟩
  · linarith
  · linarith

/-- The comparisons `L_i - L_l ≥ 0` of the leading reference logarithm `L_i` against every later node `l`
(local copy of the gap comparisons of `OneRateLayers.ChartRoomThresholds`, same expression shape). -/
private def leadGapComparisons (m : ℕ) (i : Fin m) : List (RateExpression m × ℝ) :=
  (List.finRange m).filterMap fun l =>
    if i < l then some (.add (.logarithm i) (.mul (.constant (-1)) (.logarithm l)), 0) else none

private theorem mem_leadGapComparisons {m : ℕ} {i l : Fin m} (hil : i < l) :
    (RateExpression.add (.logarithm i) (.mul (.constant (-1)) (.logarithm l)), (0 : ℝ)) ∈
      leadGapComparisons m i := by
  unfold leadGapComparisons
  rw [List.mem_filterMap]
  exact ⟨l, List.mem_finRange l, by simp [hil]⟩

private theorem leadGap_chartComparison {m : ℕ} (i : Fin m) {e : RateExpression m × ℝ}
    (he : e ∈ leadGapComparisons m i) : ChartComparison e := by
  unfold leadGapComparisons at he
  obtain ⟨l, -, hl⟩ := List.mem_filterMap.mp he
  split_ifs at hl with hil
  cases hl
  exact Or.inr ⟨i, l, hil, rfl⟩

/-- A primary combination on a band room is bounded by the sum of the absolute values of its coefficients,
times `e`, times the leading reference scale: the terms below the leading node vanish. Private copy of
`chart_primary_norm_le`, with the same statement. -/
private theorem separated_primary_norm_le (c : Space m) (i : Fin m) (hlow : ∀ l, l < i → c l = 0)
    {R : PacketRequest m n k b} (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (hj : j ≤ i) (hz : z ∈ (T.geometry.room sign j).domain)
    (herr : T.geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re) :
    ‖∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z‖ ≤
      (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by
  have hterm : ∀ l, ‖(c l : ℂ) * (T.geometry.determination sign j).scale l z‖ ≤
      |c l| * (Real.exp 1 * Real.exp (T.path.referenceLog i z.re)) := by
    intro l
    by_cases hli : l < i
    · rw [hlow l hli]
      simp
    · have hli' : i ≤ l := not_lt.mp hli
      have hre := T.geometry.angular_real sign j l z (hj.trans hli') hz
      have h1 := (abs_le.mp hre).2
      have h2 : T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re := by
        rcases hli'.eq_or_lt with h | h
        · exact le_of_eq (by rw [h])
        · exact hgap l h
      have hnorm : ‖(T.geometry.determination sign j).scale l z‖ ≤
          Real.exp 1 * Real.exp (T.path.referenceLog i z.re) := by
        rw [BandDetermination.scale, Complex.norm_exp, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
  calc ‖∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z‖
      ≤ ∑ l, ‖(c l : ℂ) * (T.geometry.determination sign j).scale l z‖ := norm_sum_le _ _
    _ ≤ ∑ l, |c l| * (Real.exp 1 * Real.exp (T.path.referenceLog i z.re)) :=
        Finset.sum_le_sum (fun l _ => hterm l)
    _ = (∑ l, |c l|) * (Real.exp 1 * Real.exp (T.path.referenceLog i z.re)) := by
        rw [Finset.sum_mul]
    _ = (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by
        simp only [FreePath.scale]
        ring

namespace MixedSeparatedChart

variable (X : MixedSeparatedChart G c₀ word A)

/-- The ordinary clock of the separated chart is bounded on the box room. -/
private theorem boxRoom_clock_bound :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ w ∈ X.boxRoom, ‖(X.baseData.clock 0).value w‖ ≤ K₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center X.radius
  have hK_compact : IsCompact Kset := isCompact_closedBall center X.radius
  have hK_nonempty : Kset.Nonempty :=
    ⟨center, Metric.mem_closedBall_self X.radius_pos.le⟩
  have hK_ord : Kset ⊆ X.baseData.ordinaryDomain := by
    intro w hw
    apply X.ball_inside
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hw).trans_lt (by nlinarith [X.radius_pos])
  have hK_dom : Kset ⊆ (X.baseData.clock 0).domain := by
    intro w hw
    have hord := hK_ord hw
    change w ∈ X.baseExtension.domain ∩ (X.baseData.clock 0).domain ∩
      (X.baseData.clock 1).domain ∩ ⋂ j, (X.baseData.bounded j).domain at hord
    exact hord.1.1.2
  have hcont : ContinuousOn (fun w => ‖(X.baseData.clock 0).value w‖) Kset :=
    ((X.baseData.clock 0).analytic.continuousOn.mono hK_dom).norm
  obtain ⟨w₀, hw₀, hmax⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
  refine ⟨max 1 ‖(X.baseData.clock 0).value w₀‖, by positivity, ?_⟩
  intro w hw
  have hwK : w ∈ Kset := Metric.ball_subset_closedBall hw.1.2
  exact (hmax hwK).trans (le_max_right _ _)

/-- The ordinary part of the second clock is bounded on the box room. -/
private theorem boxRoom_detuning_clock_bound :
    ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ w ∈ X.boxRoom, ‖(X.baseData.clock 1).value w‖ ≤ K₁ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center X.radius
  have hK_compact : IsCompact Kset := isCompact_closedBall center X.radius
  have hK_nonempty : Kset.Nonempty :=
    ⟨center, Metric.mem_closedBall_self X.radius_pos.le⟩
  have hK_ord : Kset ⊆ X.baseData.ordinaryDomain := by
    intro w hw
    apply X.ball_inside
    apply Metric.mem_ball.mpr
    exact (Metric.mem_closedBall.mp hw).trans_lt (by nlinarith [X.radius_pos])
  have hK_dom : Kset ⊆ (X.baseData.clock 1).domain := by
    intro w hw
    have hord := hK_ord hw
    change w ∈ X.baseExtension.domain ∩ (X.baseData.clock 0).domain ∩
      (X.baseData.clock 1).domain ∩ ⋂ j, (X.baseData.bounded j).domain at hord
    exact hord.1.2
  have hcont : ContinuousOn (fun w => ‖(X.baseData.clock 1).value w‖) Kset :=
    ((X.baseData.clock 1).analytic.continuousOn.mono hK_dom).norm
  obtain ⟨w₀, hw₀, hmax⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
  refine ⟨max 1 ‖(X.baseData.clock 1).value w₀‖, by positivity, ?_⟩
  intro w hw
  have hwK : w ∈ Kset := Metric.ball_subset_closedBall hw.1.2
  exact (hmax hwK).trans (le_max_right _ _)

/-- The detuning coefficient of the separated clocks vanishes below its leading node. -/
private theorem mixedDetuning_zero_below (A : PrimitiveFlagMap (.mixed S C) D) (c₀ : ℝ) {l : Fin m}
    (hl : l < mixedDetuningNode A c₀) : mixedDetuningCoeff A c₀ l = 0 := by
  classical
  by_contra hnz
  have hmem : l ∈ Finset.univ.filter (fun j : Fin m => mixedDetuningCoeff A c₀ j ≠ 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
  have hmin : leadIndex (mixedDetuningCoeff A c₀) ≤ (l : WithTop (Fin m)) := by
    unfold leadIndex
    exact Finset.min_le hmem
  cases hidx : leadIndex (mixedDetuningCoeff A c₀) with
  | top =>
      rw [hidx] at hmin
      exact absurd hmin (by simp)
  | coe x =>
      have hnode : mixedDetuningNode A c₀ = x := by
        unfold mixedDetuningNode
        rw [hidx, ← WithTop.some_eq_coe]
        rfl
      rw [hidx] at hmin
      rw [hnode] at hl
      exact (not_le_of_gt hl) (WithTop.coe_le_coe.mp hmin)

/-- Two-sided modulus bounds of a band scale at a real point of its room, from the angular error
bound once the error is at most one. -/
private theorem scale_norm_bounds {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} (T : PacketTest F n b R) (sign : Bool) (j l : Fin m)
    (hjl : j ≤ l) (z : ℂ) (hz : z ∈ (T.geometry.room sign j).domain)
    (herr : T.geometry.error.value z.re ≤ 1) :
    Real.exp (-1) * Real.exp (T.path.referenceLog l z.re) ≤
        ‖(T.geometry.determination sign j).scale l z‖ ∧
      ‖(T.geometry.determination sign j).scale l z‖ ≤
        Real.exp 1 * Real.exp (T.path.referenceLog l z.re) := by
  have hre := abs_le.mp (T.geometry.angular_real sign j l z hjl hz)
  simp only [BandDetermination.scale, Complex.norm_exp]
  simp only [← Real.exp_add]
  constructor
  · apply Real.exp_le_exp.mpr
    linarith [hre.1, hre.2]
  · apply Real.exp_le_exp.mpr
    linarith [hre.1, hre.2]

/-- Small moduli for the ratio clause: a modulus `δ` and a gap `g ≥ 0` with `e^{-g} ≤ δ`, such that the
primary and detuning coefficient sums, times `e δ`, are below the prescribed bounds. -/
private theorem sep_modulus_exists (α ρ Cc Dsum e ζ : ℝ) (hα : 0 < α) (hρ : 0 < ρ) (hζ : 0 < ζ)
    (he : 0 < e) (hCc : 0 ≤ Cc) (hD : 0 ≤ Dsum) :
    ∃ δ g : ℝ, 0 < δ ∧ 0 ≤ g ∧ Real.exp (-g) ≤ δ ∧
      Cc * (e * δ) ≤ α * ζ / 2 ∧ Dsum * (e * δ) ≤ ρ * α * ζ / 4 := by
  obtain ⟨δ, hδ⟩ : ∃ δ' : ℝ, δ' = min (α * ζ / (2 * e * (Cc + 1)))
      (ρ * α * ζ / (4 * e * (Dsum + 1))) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    rw [hδ]
    apply lt_min
    · exact div_pos (mul_pos hα hζ) (mul_pos (mul_pos two_pos he) (by linarith))
    · exact div_pos (mul_pos (mul_pos hρ hα) hζ) (mul_pos (mul_pos (by norm_num) he) (by linarith))
  have hδ1 : δ ≤ α * ζ / (2 * e * (Cc + 1)) := by
    rw [hδ]; exact min_le_left _ _
  have hδ2 : δ ≤ ρ * α * ζ / (4 * e * (Dsum + 1)) := by
    rw [hδ]; exact min_le_right _ _
  have hCδ : Cc * (e * δ) ≤ α * ζ / 2 := by
    have h := (le_div_iff₀ (mul_pos (mul_pos two_pos he) (by linarith : (0:ℝ) < Cc + 1))).mp hδ1
    nlinarith [h, mul_pos he hδpos]
  have hDδ : Dsum * (e * δ) ≤ ρ * α * ζ / 4 := by
    have h := (le_div_iff₀ (mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) he)
      (by linarith : (0:ℝ) < Dsum + 1))).mp hδ2
    nlinarith [h, mul_pos he hδpos]
  obtain ⟨g, hg⟩ : ∃ g' : ℝ, g' = max 0 (Real.log (1 / δ)) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := by rw [hg]; exact le_max_left _ _
  have hgδ : Real.exp (-g) ≤ δ := by
    have hlog : Real.log (1 / δ) ≤ g := by rw [hg]; exact le_max_right _ _
    calc Real.exp (-g) ≤ Real.exp (-Real.log (1 / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = δ := by rw [Real.exp_neg, Real.exp_log (one_div_pos.mpr hδpos), one_div, inv_inv]
  exact ⟨δ, g, hδpos, hg0, hgδ, hCδ, hDδ⟩

/-- The side weight dominates the detuning coefficient sum. -/
private theorem sep_side_big (R D P Y : ℝ) (hR : 0 ≤ R) (hP : 0 < P)
    (hY : Y * P = 4 * (1 + D)) : 4 * (1 + D) ≤ (2 + (R + Y)) * P := by
  nlinarith [mul_nonneg hR hP.le]

/-- The coefficient sums of the two clocks combine linearly. -/
private theorem sep_detuning_sum {m : ℕ} (c1 c0 : Fin m → ℝ) (c₀ : ℝ) (Z : Fin m → ℂ) :
    ∑ l, ((c1 l - c₀ * c0 l : ℝ) : ℂ) * Z l =
      (∑ l, (c1 l : ℂ) * Z l) - (c₀ : ℂ) * ∑ l, (c0 l : ℂ) * Z l := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  push_cast
  ring

/-- The detuning sum is bounded by its coefficient sum times the modulus of the scales above the leading
node, and the leading sum is bounded below by the leading scale minus the modulus of the later terms. -/
private theorem sep_sum_norm_bounds {m : ℕ} (c d : Fin m → ℝ) (i : Fin m) (Z : Fin m → ℂ)
    (α ζ e δ E : ℝ) (hlow : ∀ l, l < i → c l = 0) (hd0 : ∀ l, l ≤ i → d l = 0)
    (hci : c i = α) (hα : 0 < α) (he : 0 ≤ e) (hδ : 0 ≤ δ) (hE : 0 ≤ E)
    (hZi : ζ * E ≤ ‖Z i‖) (hZl : ∀ l, i < l → ‖Z l‖ ≤ e * (δ * E)) :
    ‖∑ l, ((d l : ℝ) : ℂ) * Z l‖ ≤ (∑ l, |d l|) * (e * (δ * E)) ∧
      α * (ζ * E) - (∑ l, |c l|) * (e * (δ * E)) ≤ ‖∑ l, ((c l : ℝ) : ℂ) * Z l‖ := by
  have hXnn : 0 ≤ e * (δ * E) := mul_nonneg he (mul_nonneg hδ hE)
  have hterm : ∀ l, ‖((d l : ℝ) : ℂ) * Z l‖ ≤ |d l| * (e * (δ * E)) := by
    intro l
    by_cases hl : l ≤ i
    · rw [hd0 l hl]
      simp
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hZl l (not_le.mp hl)) (abs_nonneg _)
  have hcterm : ∀ l, l ≠ i → ‖((c l : ℝ) : ℂ) * Z l‖ ≤ |c l| * (e * (δ * E)) := by
    intro l hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · rw [hlow l hl]
      simp
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hZl l hl) (abs_nonneg _)
  constructor
  · rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun l _ => hterm l))
  · have hi_term : α * (ζ * E) ≤ ‖((c i : ℝ) : ℂ) * Z i‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hci, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left hZi hα.le
    have hrest : ‖∑ l ∈ Finset.univ.erase i, ((c l : ℝ) : ℂ) * Z l‖ ≤
        (∑ l, |c l|) * (e * (δ * E)) := by
      calc ‖∑ l ∈ Finset.univ.erase i, ((c l : ℝ) : ℂ) * Z l‖
          ≤ ∑ l ∈ Finset.univ.erase i, ‖((c l : ℝ) : ℂ) * Z l‖ := norm_sum_le _ _
        _ ≤ ∑ l ∈ Finset.univ.erase i, |c l| * (e * (δ * E)) :=
            Finset.sum_le_sum (fun l hl => hcterm l (Finset.ne_of_mem_erase hl))
        _ ≤ ∑ l, |c l| * (e * (δ * E)) :=
            Finset.sum_le_univ_sum_of_nonneg (fun l => mul_nonneg (abs_nonneg _) hXnn)
        _ = (∑ l, |c l|) * (e * (δ * E)) := (Finset.sum_mul _ _ _).symm
    have hsplit' : ∑ l, ((c l : ℝ) : ℂ) * Z l = ((c i : ℝ) : ℂ) * Z i +
        ∑ l ∈ Finset.univ.erase i, ((c l : ℝ) : ℂ) * Z l :=
      (Finset.add_sum_erase Finset.univ (fun l => ((c l : ℝ) : ℂ) * Z l)
        (Finset.mem_univ i)).symm
    have h1 := norm_sub_norm_le (((c i : ℝ) : ℂ) * Z i)
      (-(∑ l ∈ Finset.univ.erase i, ((c l : ℝ) : ℂ) * Z l))
    rw [sub_neg_eq_add, norm_neg, ← hsplit'] at h1
    linarith

/-- The real parts of the detuning terms are dominated by the leading real part, which is controlled by
the real part of the leading clock. -/
private theorem sep_real_part_bound {m : ℕ} (d : Fin m → ℝ) (i : Fin m) (Z : Fin m → ℂ)
    (Ksd α ρ K₀ L : ℝ) (hd0 : ∀ l, l ≤ i → d l = 0) (hKsd : 0 < Ksd)
    (hρ : 0 < ρ) (hZi : 0 ≤ (Z i).re) (hpos : ∀ l, i < l → 0 < (Z l).re)
    (hratio : ∀ l, i < l → Ksd * (Z l).re ≤ (Z i).re)
    (hbig : 4 * (1 + ∑ l, |d l|) ≤ Ksd * (α * min 1 ρ))
    (hReL : α / 2 * (Z i).re - K₀ ≤ L) (hLK : 0 ≤ L + K₀) :
    ∑ l, |d l| * |(Z l).re| ≤ (ρ / 2) * (L + K₀) := by
  have hS_le : ∀ l, Ksd * (|d l| * |(Z l).re|) ≤ |d l| * (Z i).re := by
    intro l
    by_cases hl : l ≤ i
    · rw [hd0 l hl]
      simp
    · have hil : i < l := not_le.mp hl
      rw [abs_of_pos (hpos l hil)]
      calc Ksd * (|d l| * (Z l).re) = |d l| * (Ksd * (Z l).re) := by ring
        _ ≤ |d l| * (Z i).re := mul_le_mul_of_nonneg_left (hratio l hil) (abs_nonneg _)
  have hS_sum : Ksd * (∑ l, |d l| * |(Z l).re|) ≤ (∑ l, |d l|) * (Z i).re := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum (fun l _ => hS_le l)
  have hmin_pos : 0 < min 1 ρ := lt_min one_pos hρ
  have hmin_le : min 1 ρ ≤ ρ := min_le_right _ _
  have hS_bd : (∑ l, |d l| * |(Z l).re|) ≤ (α * min 1 ρ / 4) * (Z i).re := by
    have h1 : Ksd * (∑ l, |d l| * |(Z l).re|) ≤ Ksd * ((α * min 1 ρ / 4) * (Z i).re) := by
      calc Ksd * (∑ l, |d l| * |(Z l).re|) ≤ (∑ l, |d l|) * (Z i).re := hS_sum
        _ ≤ (Ksd * (α * min 1 ρ) / 4) * (Z i).re :=
            mul_le_mul_of_nonneg_right (by linarith) hZi
        _ = Ksd * ((α * min 1 ρ / 4) * (Z i).re) := by ring
    exact le_of_mul_le_mul_left h1 hKsd
  have h2 : α * (Z i).re ≤ 2 * (L + K₀) := by linarith
  have h3 : (α * min 1 ρ / 4) * (Z i).re ≤ (min 1 ρ / 4) * (2 * (L + K₀)) := by
    have := mul_le_mul_of_nonneg_left h2 (div_nonneg hmin_pos.le (by norm_num : (0:ℝ) ≤ 4))
    calc (α * min 1 ρ / 4) * (Z i).re = (min 1 ρ / 4) * (α * (Z i).re) := by ring
      _ ≤ (min 1 ρ / 4) * (2 * (L + K₀)) := this
  have h4 : (min 1 ρ / 4) * (2 * (L + K₀)) ≤ (ρ / 2) * (L + K₀) := by
    have e1 : (min 1 ρ / 4) * (2 * (L + K₀)) = (min 1 ρ / 2) * (L + K₀) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_right (by linarith) hLK
  linarith

/-- The ratio clause: a detuning bounded by the modulus times the leading scale, against a leading
combination bounded below by the leading scale. -/
private theorem sep_ratio_final (ρ α ζ KH K₀ ER nH nL Dp : ℝ) (hρ : 0 < ρ)
    (hnH : nH ≤ Dp + KH) (hDp : Dp ≤ ρ * α * ζ / 4 * ER)
    (hkey : KH + ρ * K₀ + 1 ≤ ρ * α * ζ / 4 * ER) (hnL : α * ζ / 2 * ER - K₀ ≤ nL) :
    nH < ρ * nL := by
  have h2 : ρ * (α * ζ / 2 * ER - K₀) ≤ ρ * nL := mul_le_mul_of_nonneg_left hnL hρ.le
  have h3 : ρ * (α * ζ / 2 * ER - K₀) = ρ * α * ζ / 2 * ER - ρ * K₀ := by ring
  linarith

/-- The third clause: the real part of the detuning is dominated by `ρ` times the real part of the leading
combination, once that real part exceeds the threshold `M₂`. -/
private theorem sep_third_final (ρ R L S KH K₀ M₂ : ℝ) (hρ : 0 < ρ) (habs : |R| ≤ S + KH)
    (hS : S ≤ ρ / 2 * (L + K₀)) (hM : M₂ < L) (hM₂ : ρ * M₂ = ρ * K₀ + 2 * KH) :
    |R| < ρ * L := by
  have h1 : ρ * M₂ < ρ * L := mul_lt_mul_of_pos_left hM hρ
  have h2 : ρ / 2 * (L + K₀) = ρ * L / 2 + ρ * K₀ / 2 := by ring
  linarith

/-- Proof sketch. As `MixedComparableChart.central_cover`; the detuning is now primary with later leading node, so
`|Re (W - c₀ L)| = |Re H| ≤ C_H (∑_{l ≥ i'} |Re Z_l| + 1)` and the side dominance of the leading band
(`2 + 4 (1 + ∑ |c^H_l|) / (A_L min 1 ratioRadius) ≤` the plan side weight, inward buffer) gives
`|Re H| < ratioRadius · Re L` (the third clause of `mixedComparableDomain` bounds only the real part) and,
by the modulus hierarchy (`‖Z_l‖ / ‖Z_i‖ → 0` for `l > i`), `‖H/L‖ < ratioRadius` far out (`08-mixed.tex:224–240`). The side constant is
chosen relative to the cone width as in `08-mixed.tex:242–246` ("Choose 𝒜 so that 2 K₀ C_H / 𝒜 < κ/4"): the
detuning term of the bound is divided by `min 1 ratioRadius`, so `C_H / 𝒜 ≤ min 1 ratioRadius / 4` with
`C_H = 1 + ∑ |c^H_l|`, while the real-detuning part `|Re H| / Re L` need not tend to zero. -/
theorem central_cover : ∀ (W : PacketRequest m n k b),
    2 + (4 * ∑ l, |mixedRatioCoeff A l| + 4 * ∑ l, |mixedDetuningRatioCoeff A c₀ l| +
        4 * (1 + ∑ l, |mixedDetuningCoeff A c₀ l|) / (mixedLeadCoeff A * min 1 X.passage.ratioRadius)) ≤
      W.minimumSideWeight →
    ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus), ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        (∀ sign (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → T.ordinary.value z ∈ X.boxRoom) →
        ChartTestRooms (X.baseExtension.restrict X.radius X.radius_pos) T → T.geometry.constant ≤ M →
        T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j.val ≤ (mixedLeadNode A).val →
          z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
          T.input z ∈ mixedCentralDomain X.passage (X.baseData.restrict X.radius X.radius_pos) := by
  intro W hW M p ε
  let i : Fin m := mixedLeadNode A
  let c : Space m := (mixedPrimary A).coefficient
  let α : ℝ := mixedLeadCoeff A
  have hα : 0 < α := mixedLeadCoeff_pos A
  have hlow : ∀ l, l < i → c l = 0 := (mixedPrimary A).positive_leading.choose_spec.2
  have hcoeff : clockCoefficients (A.clockExpression 0) = c := by
    have hr := (mixed_first_clock_primary A).choose_spec
    change clockCoefficients (A.clockExpression 0) = (mixedPrimary A).coefficient
    rw [hr]
    rfl
  have hratio : ∀ l, mixedRatioCoeff A l = if l = i then 0 else c l / c i := by
    intro l
    unfold mixedRatioCoeff
    rfl
  have hsideW : 2 + 4 * ∑ l, |if l = i then 0 else c l / c i| ≤ W.minimumSideWeight := by
    have hsum : ∑ l, |mixedRatioCoeff A l| = ∑ l, |if l = i then 0 else c l / c i| :=
      Finset.sum_congr rfl (fun l _ => by rw [hratio l])
    have hnn1 : 0 ≤ 4 * ∑ l, |mixedDetuningRatioCoeff A c₀ l| :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
    have hnn2 : 0 ≤ 4 * (1 + ∑ l, |mixedDetuningCoeff A c₀ l|) /
        (mixedLeadCoeff A * min 1 X.passage.ratioRadius) := by
      apply div_nonneg
      · have : 0 ≤ ∑ l, |mixedDetuningCoeff A c₀ l| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      · exact mul_nonneg hα.le (le_min zero_le_one X.passage.ratioRadius_positive.le)
    linarith
  have hci : c i = α := rfl
  obtain ⟨H₁, hH₁, hdom⟩ : ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension D) (T : PacketTest F n b R),
        ChartTestRooms E T →
        2 + 4 * ∑ l, |if l = i then 0 else c l / c i| ≤ T.geometry.sideWeight →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ i → z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re →
          c i / 2 * ((T.geometry.determination sign j).scale i z).re ≤
            (∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z).re :=
    chart_primary_dominance c i (by rw [hci]; exact hα) hlow M p ε
  -- constants of the ratio test
  have hρ : 0 < X.passage.ratioRadius := X.passage.ratioRadius_positive
  have hmin_pos : 0 < min 1 X.passage.ratioRadius := lt_min one_pos hρ
  have hmin_le : min 1 X.passage.ratioRadius ≤ X.passage.ratioRadius := min_le_right _ _
  have hαm : 0 < α * min 1 X.passage.ratioRadius := mul_pos hα hmin_pos
  have hD_nn : 0 ≤ ∑ l, |mixedDetuningCoeff A c₀ l| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hC_nn : 0 ≤ ∑ l, |c l| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hRat_nn : 0 ≤ 4 * ∑ l, |mixedRatioCoeff A l| +
      4 * ∑ l, |mixedDetuningRatioCoeff A c₀ l| := by
    have h1 : 0 ≤ ∑ l, |mixedRatioCoeff A l| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have h2 : 0 ≤ ∑ l, |mixedDetuningRatioCoeff A c₀ l| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  obtain ⟨Ksd, hKsd⟩ : ∃ K' : ℝ, K' = 2 + (4 * ∑ l, |mixedRatioCoeff A l| +
      4 * ∑ l, |mixedDetuningRatioCoeff A c₀ l| +
      4 * (1 + ∑ l, |mixedDetuningCoeff A c₀ l|) / (α * min 1 X.passage.ratioRadius)) :=
    ⟨_, rfl⟩
  have hKsd_W : Ksd ≤ W.minimumSideWeight := by rw [hKsd]; exact hW
  have hY_nn : 0 ≤ 4 * (1 + ∑ l, |mixedDetuningCoeff A c₀ l|) /
      (α * min 1 X.passage.ratioRadius) :=
    div_nonneg (by linarith) hαm.le
  have hKsd_pos : 0 < Ksd := by rw [hKsd]; linarith
  have hKsd_big : 4 * (1 + ∑ l, |mixedDetuningCoeff A c₀ l|) ≤
      Ksd * (α * min 1 X.passage.ratioRadius) := by
    have hY : 4 * (1 + ∑ l, |mixedDetuningCoeff A c₀ l|) / (α * min 1 X.passage.ratioRadius) *
        (α * min 1 X.passage.ratioRadius) = 4 * (1 + ∑ l, |mixedDetuningCoeff A c₀ l|) :=
      div_mul_cancel₀ _ hαm.ne'
    rw [hKsd]
    exact sep_side_big _ _ _ _ hRat_nn hαm hY
  -- real-part ratio test of the later scales
  obtain ⟨HK, hHK, hkey⟩ : ∃ HK : RateThreshold m, (∀ e ∈ HK.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension D) (T : PacketTest F n b R),
        ChartTestRooms E T → Ksd ≤ T.geometry.sideWeight →
        (∀ u, T.geometry.commonStart < u → T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ i → z ∈ (T.geometry.room sign j).domain →
          HK.Ready T.path z.re → ∀ l, i < l →
            Ksd * (flagScales E (T.input z) l).re ≤ (flagScales E (T.input z) i).re :=
    chart_ratio_dominance i Ksd hKsd_pos.le ε
  obtain ⟨K₀, hK₀nn, hK₀⟩ := X.boxRoom_clock_bound
  obtain ⟨K₁, hK₁nn, hK₁⟩ := X.boxRoom_detuning_clock_bound
  obtain ⟨KH, hKH⟩ : ∃ KH' : ℝ, KH' = K₁ + |c₀| * K₀ := ⟨_, rfl⟩
  have hKH_nn : 0 ≤ KH := by
    rw [hKH]; exact add_nonneg hK₁nn (mul_nonneg (abs_nonneg _) hK₀nn)
  obtain ⟨M₂, hM₂⟩ : ∃ M₂' : ℝ, M₂' = K₀ + 2 * KH / X.passage.ratioRadius := ⟨_, rfl⟩
  have hM₂_nn : 0 ≤ M₂ := by
    rw [hM₂]; exact add_nonneg hK₀nn (div_nonneg (by linarith) hρ.le)
  have hρM₂ : X.passage.ratioRadius * M₂ = X.passage.ratioRadius * K₀ + 2 * KH := by
    have hρne : X.passage.ratioRadius ≠ 0 := hρ.ne'
    rw [hM₂]; field_simp
  obtain ⟨T₀, hT₀, hsector⟩ := clockSector_of_bounds_local (α / 2)
    ((∑ l, |c l|) * Real.exp 1) K₀ (max X.passage.threshold M₂) X.passage.slope p
    (half_pos hα)
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hζ : 0 < Real.exp (-1) := Real.exp_pos _
  -- the modulus δ of the ratio clause and the gap g between the leading node and later nodes
  obtain ⟨δ, g, hδpos, hg0, hgδ, hCδ, hDδ⟩ := sep_modulus_exists α X.passage.ratioRadius
    (∑ l, |c l|) (∑ l, |mixedDetuningCoeff A c₀ l|) (Real.exp 1) (Real.exp (-1)) hα hρ hζ hexp1
    hC_nn hD_nn
  -- the height beyond which the ratio clause holds
  obtain ⟨Q, hQ⟩ : ∃ Q' : ℝ, Q' = 4 * (KH + X.passage.ratioRadius * K₀ + 1) /
      (X.passage.ratioRadius * α * Real.exp (-1)) := ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    rw [hQ]
    apply div_pos (by nlinarith [mul_nonneg hρ.le hK₀nn, hKH_nn])
    exact mul_pos (mul_pos hρ hα) hζ
  have hQ_key : (X.passage.ratioRadius * α * Real.exp (-1) / 4) * Q =
      KH + X.passage.ratioRadius * K₀ + 1 := by
    have hρne : X.passage.ratioRadius ≠ 0 := hρ.ne'
    have hαne : α ≠ 0 := hα.ne'
    have hζne : Real.exp (-1) ≠ 0 := hζ.ne'
    rw [hQ]
    field_simp
  obtain ⟨T₁, hT₁⟩ : ∃ T' : ℝ, T' = Real.log Q := ⟨_, rfl⟩
  have hexpT₁ : ∀ x : ℝ, T₁ ≤ x → Q ≤ Real.exp x := by
    intro x hx
    rw [hT₁] at hx
    calc Q = Real.exp (Real.log Q) := (Real.exp_log hQpos).symm
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hx
  -- the comparisons of the threshold
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m :=
    ⟨H₁.comparisons ++ (HK.comparisons ++ ((.logarithm i, T₀) :: (.logarithm last, Real.exp u₁) ::
      (.logarithm i, T₁) :: allGapComparisons m g))⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append, List.mem_cons] at he
    rcases he with he₁ | he₂ | rfl | rfl | rfl | he_gap
    · exact hH₁ e he₁
    · exact hHK e he₂
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · obtain ⟨a', b', hab, rfl⟩ := mem_allGapComparisons.mp he_gap
      exact Or.inr ⟨a', b', hab, rfl⟩
  intro T h_box h_rooms h_const h_buf h_poly h_err sign j z hj hz h_ready
  have hji : j ≤ i := Fin.le_def.mpr hj
  have hz_box : T.ordinary.value z ∈ X.boxRoom := h_box sign j z hz
  have h_ord_eq : complexOrdinaryPart (T.input z) = T.ordinary.value z :=
    complexOrdinaryPart_input T z
  have hside : 2 + 4 * ∑ l, |if l = i then 0 else c l / c i| ≤ T.geometry.sideWeight :=
    hsideW.trans T.side_weight_guard
  have hKside : Ksd ≤ T.geometry.sideWeight := hKsd_W.trans T.side_weight_guard
  have hdom' : c i / 2 * ((T.geometry.determination sign j).scale i z).re ≤
      (∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z).re :=
    hdom (X.baseExtension.restrict X.radius X.radius_pos) T h_rooms hside h_const h_buf h_poly
      h_err sign j z hji hz (fun e he => h_ready e (List.mem_append_left _ he))
  have hHK_ready : HK.Ready T.path z.re := fun e he => h_ready e (by simp [H, he])
  have hstart : T.path.start < z.re := by
    have h1 := hz.1
    rw [T.geometry.common_start] at h1
    exact lt_of_le_of_lt T.geometry.path_start h1
  have hlast : T.path.smallestNode = last := by
    apply Fin.ext
    have h := T.path.smallest_last
    simp only [last]
    omega
  have hu₁_le : u₁ ≤ z.re := by
    have h₂ := h_ready (.logarithm last, Real.exp u₁) (by simp [H])
    change Real.exp u₁ ≤ T.path.referenceLog last z.re at h₂
    rw [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h₂
    exact h₂
  have herr_one : T.geometry.error.value z.re ≤ 1 := (h_err z.re).trans (hu₁ z.re hu₁_le)
  have hxT : T₀ ≤ T.path.referenceLog i z.re := by
    have hlog := h_ready (.logarithm i, T₀) (by simp [H])
    change T₀ ≤ T.path.referenceLog i z.re at hlog
    exact hlog
  have hT₁x : T₁ ≤ T.path.referenceLog i z.re := by
    have hlog := h_ready (.logarithm i, T₁) (by simp [H])
    change T₁ ≤ T.path.referenceLog i z.re at hlog
    exact hlog
  -- gaps of the reference logarithms
  have hgapL : ∀ l, i < l → g ≤ T.path.referenceLog i z.re - T.path.referenceLog l z.re := by
    intro l hil
    have hS : (gapExpression i l, g) ∈ allGapComparisons m g :=
      mem_allGapComparisons.mpr ⟨i, l, hil, rfl⟩
    have hmem : (gapExpression i l, g) ∈ H.comparisons := by simp [H, hS]
    have h := h_ready _ hmem
    change g ≤ T.path.referenceLog i z.re + -1 * T.path.referenceLog l z.re at h
    linarith
  have hgap : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re := by
    intro l hil
    linarith [hgapL l hil]
  have hexp_gap : ∀ l, i < l → Real.exp (T.path.referenceLog l z.re) ≤
      δ * Real.exp (T.path.referenceLog i z.re) := by
    intro l hil
    have h1 := hgapL l hil
    calc Real.exp (T.path.referenceLog l z.re)
        ≤ Real.exp (T.path.referenceLog i z.re - g) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (-g) * Real.exp (T.path.referenceLog i z.re) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ δ * Real.exp (T.path.referenceLog i z.re) :=
          mul_le_mul_of_nonneg_right hgδ (Real.exp_pos _).le
  -- the scales of this test
  set E := X.baseExtension.restrict X.radius X.radius_pos with hE
  set Y : MixedChartData A E := X.baseData.restrict X.radius X.radius_pos with hY
  set w : ComplexSpace n := T.ordinary.value z with hw
  set Z := fun l => (T.geometry.determination sign j).scale l z with hZ
  have hscale : ∀ l, flagScales E (T.input z) l = Z l := fun l =>
    flagScales_input_eq_scale E T hz (h_rooms.1 sign j z hz) l
  have hZlo : ∀ l, j ≤ l → Real.exp (-1) * Real.exp (T.path.referenceLog l z.re) ≤ ‖Z l‖ :=
    fun l hjl => (scale_norm_bounds T sign j l hjl z hz herr_one).1
  have hZhi : ∀ l, j ≤ l → ‖Z l‖ ≤ Real.exp 1 * Real.exp (T.path.referenceLog l z.re) :=
    fun l hjl => (scale_norm_bounds T sign j l hjl z hz herr_one).2
  have hZpos : ∀ l, j ≤ l → 0 < (Z l).re := by
    intro l hjl
    have hbuf : Real.exp (T.path.referenceLog l z.re) /
        (1 + T.path.referenceLog l z.re) ^ T.geometry.bufferPower ≤ (Z l).re := by
      simpa [Z, FreePath.scale] using T.geometry.retained_buffer sign j l z hjl hz
    have hL1 : 0 < 1 + T.path.referenceLog l z.re := by
      have := T.geometry.reference_positive sign j l z.re hz.1
      linarith
    exact lt_of_lt_of_le (div_pos (Real.exp_pos _) (pow_pos hL1 _)) hbuf
  have hZratio : ∀ l, i < l → Ksd * (Z l).re ≤ (Z i).re := by
    intro l hil
    have h1 := hkey E T h_rooms hKside (fun u _ => h_err u) sign j z hji hz hHK_ready l hil
    rw [hscale l, hscale i] at h1
    exact h1
  have hdet_zero : ∀ l, l ≤ i → mixedDetuningCoeff A c₀ l = 0 := fun l hl =>
    mixedDetuning_zero_below A c₀ (lt_of_le_of_lt hl X.detuning_lead)
  have hexp_nonneg : 0 ≤ Real.exp (T.path.referenceLog i z.re) := (Real.exp_pos _).le
  have hZi : Real.exp (-1) * Real.exp (T.path.referenceLog i z.re) ≤ ‖Z i‖ := hZlo i hji
  have hZl : ∀ l, i < l → ‖Z l‖ ≤
      Real.exp 1 * (δ * Real.exp (T.path.referenceLog i z.re)) := fun l hil =>
    (hZhi l (hji.trans hil.le)).trans
      (mul_le_mul_of_nonneg_left (hexp_gap l hil) hexp1.le)
  -- norm bounds of the detuning and of the leading combination
  obtain ⟨hdet_sum, hc_lower⟩ := sep_sum_norm_bounds c (mixedDetuningCoeff A c₀) i Z α
    (Real.exp (-1)) (Real.exp 1) δ (Real.exp (T.path.referenceLog i z.re)) hlow hdet_zero hci
    hα hexp1.le hδpos.le hexp_nonneg hZi hZl
  -- the two clock values and the detuning as linear combinations of the scales
  have hV_eq : (Y.point (T.input z)).1.2 =
      ∑ l, (clockCoefficients (A.clockExpression 1) l : ℂ) * Z l + (Y.clock 1).value w := by
    change flagComplexClock E (A.clockExpression 1) (Y.clock 1) (T.input z) = _
    unfold flagComplexClock
    rw [h_ord_eq]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by rw [hscale l])
  have hL_eq : (Y.point (T.input z)).1.1 =
      ∑ l, ((c l : ℝ) : ℂ) * Z l + (Y.clock 0).value w := by
    change flagComplexClock E (A.clockExpression 0) (Y.clock 0) (T.input z) = _
    unfold flagComplexClock
    rw [hcoeff, h_ord_eq]
    congr 1
    exact Finset.sum_congr rfl (fun l _ => by rw [hscale l])
  have hsplit : ∑ l, ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ) * Z l =
      (∑ l, (clockCoefficients (A.clockExpression 1) l : ℂ) * Z l) -
        (c₀ : ℂ) * ∑ l, ((clockCoefficients (A.clockExpression 0) l : ℝ) : ℂ) * Z l :=
    sep_detuning_sum (clockCoefficients (A.clockExpression 1))
      (clockCoefficients (A.clockExpression 0)) c₀ Z
  rw [hcoeff] at hsplit
  have hH_eq : (Y.point (T.input z)).1.2 - (c₀ : ℂ) * (Y.point (T.input z)).1.1 =
      ∑ l, ((mixedDetuningCoeff A c₀ l : ℝ) : ℂ) * Z l +
        ((Y.clock 1).value w - (c₀ : ℂ) * (Y.clock 0).value w) := by
    rw [hsplit, hV_eq, hL_eq]
    ring
  have hrem0 : ‖(Y.clock 0).value w‖ ≤ K₀ := hK₀ w hz_box
  have hrem1 : ‖(Y.clock 1).value w‖ ≤ K₁ := hK₁ w hz_box
  have hreal0 : -K₀ ≤ ((Y.clock 0).value w).re := by
    have h := (Complex.abs_re_le_norm ((Y.clock 0).value w)).trans hrem0
    exact (abs_le.mp h).1
  have ho_norm : ‖(Y.clock 1).value w - (c₀ : ℂ) * (Y.clock 0).value w‖ ≤ KH := by
    rw [hKH]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left hrem0 (abs_nonneg c₀)
    linarith
  have hH_norm : ‖(Y.point (T.input z)).1.2 - (c₀ : ℂ) * (Y.point (T.input z)).1.1‖ ≤
      (∑ l, |mixedDetuningCoeff A c₀ l|) *
        (Real.exp 1 * (δ * Real.exp (T.path.referenceLog i z.re))) + KH := by
    rw [hH_eq]
    exact (norm_add_le _ _).trans (add_le_add hdet_sum ho_norm)
  have hL_norm_lo : α * (Real.exp (-1) * Real.exp (T.path.referenceLog i z.re)) -
      (∑ l, |c l|) * (Real.exp 1 * (δ * Real.exp (T.path.referenceLog i z.re))) - K₀ ≤
      ‖(Y.point (T.input z)).1.1‖ := by
    rw [hL_eq]
    have h1 := norm_sub_norm_le (∑ l, ((c l : ℝ) : ℂ) * Z l) (-((Y.clock 0).value w))
    rw [sub_neg_eq_add, norm_neg] at h1
    linarith [hc_lower, hrem0]
  -- the ratio clause, through the modulus of the detuning
  have hER_big : Q ≤ Real.exp (T.path.referenceLog i z.re) := hexpT₁ _ hT₁x
  have hkeyA : KH + X.passage.ratioRadius * K₀ + 1 ≤
      (X.passage.ratioRadius * α * Real.exp (-1) / 4) * Real.exp (T.path.referenceLog i z.re) := by
    rw [← hQ_key]
    exact mul_le_mul_of_nonneg_left hER_big
      (div_nonneg (mul_nonneg (mul_nonneg hρ.le hα.le) hζ.le) (by norm_num))
  have hDp : (∑ l, |mixedDetuningCoeff A c₀ l|) *
      (Real.exp 1 * (δ * Real.exp (T.path.referenceLog i z.re))) ≤
      (X.passage.ratioRadius * α * Real.exp (-1) / 4) * Real.exp (T.path.referenceLog i z.re) := by
    calc (∑ l, |mixedDetuningCoeff A c₀ l|) *
          (Real.exp 1 * (δ * Real.exp (T.path.referenceLog i z.re)))
        = ((∑ l, |mixedDetuningCoeff A c₀ l|) * (Real.exp 1 * δ)) *
            Real.exp (T.path.referenceLog i z.re) := by ring
      _ ≤ (X.passage.ratioRadius * α * Real.exp (-1) / 4) *
            Real.exp (T.path.referenceLog i z.re) :=
          mul_le_mul_of_nonneg_right hDδ hexp_nonneg
  have hB : (∑ l, |c l|) * (Real.exp 1 * (δ * Real.exp (T.path.referenceLog i z.re))) ≤
      (α * Real.exp (-1) / 2) * Real.exp (T.path.referenceLog i z.re) := by
    calc (∑ l, |c l|) * (Real.exp 1 * (δ * Real.exp (T.path.referenceLog i z.re)))
        = ((∑ l, |c l|) * (Real.exp 1 * δ)) * Real.exp (T.path.referenceLog i z.re) := by ring
      _ ≤ (α * Real.exp (-1) / 2) * Real.exp (T.path.referenceLog i z.re) :=
          mul_le_mul_of_nonneg_right hCδ hexp_nonneg
  have hLlow : (α * Real.exp (-1) / 2) * Real.exp (T.path.referenceLog i z.re) - K₀ ≤
      ‖(Y.point (T.input z)).1.1‖ := by
    linarith [hL_norm_lo, hB]
  have hratio_lt := sep_ratio_final X.passage.ratioRadius α (Real.exp (-1)) KH K₀
    (Real.exp (T.path.referenceLog i z.re)) _ _ _ hρ hH_norm hDp hkeyA hLlow
  -- sector: the leading clock is in the clock sector, and large
  have hscale_re : Real.exp (T.path.referenceLog i z.re) /
      (1 + T.path.referenceLog i z.re) ^ T.geometry.bufferPower ≤ (Z i).re := by
    simpa [Z, FreePath.scale] using T.geometry.retained_buffer sign j i z hji hz
  have hL1i : 1 ≤ 1 + T.path.referenceLog i z.re := by
    have := T.geometry.reference_positive sign j i z.re hz.1
    linarith
  have hdenom : (1 + T.path.referenceLog i z.re) ^ T.geometry.bufferPower ≤
      (1 + T.path.referenceLog i z.re) ^ p :=
    pow_le_pow_right₀ hL1i h_buf
  have hscale_re_p : Real.exp (T.path.referenceLog i z.re) /
      (1 + T.path.referenceLog i z.re) ^ p ≤ (Z i).re := by
    have hbufdenom_pos : 0 < (1 + T.path.referenceLog i z.re) ^ T.geometry.bufferPower :=
      pow_pos (by linarith) _
    have hfrac := div_le_div_of_nonneg_left
      (Real.exp_pos (T.path.referenceLog i z.re)).le hbufdenom_pos hdenom
    exact hfrac.trans hscale_re
  have hsum_re : α / 2 * (Real.exp (T.path.referenceLog i z.re) /
      (1 + T.path.referenceLog i z.re) ^ p) ≤ (∑ l, ((c l : ℝ) : ℂ) * Z l).re := by
    have hscaled := mul_le_mul_of_nonneg_left hscale_re_p (half_pos hα).le
    exact hscaled.trans hdom'
  have hL_re : α / 2 * Real.exp (T.path.referenceLog i z.re) /
      (1 + T.path.referenceLog i z.re) ^ p - K₀ ≤ ((Y.point (T.input z)).1.1).re := by
    rw [hL_eq, Complex.add_re, mul_div_assoc]
    linarith [hsum_re, hreal0]
  have hgap' : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re := hgap
  have hsum_norm : ‖∑ l, ((c l : ℝ) : ℂ) * Z l‖ ≤
      (∑ l, |c l|) * Real.exp 1 * Real.exp (T.path.referenceLog i z.re) := by
    have h := separated_primary_norm_le c i hlow T hji hz herr_one hgap'
    simpa [Z, FreePath.scale] using h
  have hL_norm : ‖(Y.point (T.input z)).1.1‖ ≤
      ((∑ l, |c l|) * Real.exp 1) * Real.exp (T.path.referenceLog i z.re) + K₀ := by
    rw [hL_eq]
    have := norm_add_le (∑ l, ((c l : ℝ) : ℂ) * Z l) ((Y.clock 0).value w)
    linarith [hsum_norm, hrem0]
  have hsecL := hsector (T.path.referenceLog i z.re) hxT (Y.point (T.input z)).1.1 hL_re hL_norm
  have hsecL' : (Y.point (T.input z)).1.1 ∈
      clockSector X.passage.threshold X.passage.slope :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hsecL.1, hsecL.2⟩
  have hM₂_lt : M₂ < ((Y.point (T.input z)).1.1).re :=
    lt_of_le_of_lt (le_max_right _ _) hsecL.1
  -- the real part of the detuning, and the third clause
  have hReL : α / 2 * (Z i).re - K₀ ≤ ((Y.point (T.input z)).1.1).re := by
    rw [hL_eq, Complex.add_re]
    have h1 : α / 2 * (Z i).re ≤ (∑ l, ((c l : ℝ) : ℂ) * Z l).re := hdom'
    linarith [hreal0]
  have hRe_H : ((Y.point (T.input z)).1.2 - (c₀ : ℂ) * (Y.point (T.input z)).1.1).re =
      ∑ l, mixedDetuningCoeff A c₀ l * (Z l).re +
        ((Y.clock 1).value w - (c₀ : ℂ) * (Y.clock 0).value w).re := by
    rw [hH_eq, Complex.add_re, Complex.re_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [Complex.re_ofReal_mul]
  have hLK : 0 ≤ ((Y.point (T.input z)).1.1).re + K₀ := by linarith
  have hS_final := sep_real_part_bound (mixedDetuningCoeff A c₀) i Z Ksd α
    X.passage.ratioRadius K₀ ((Y.point (T.input z)).1.1).re hdet_zero hKsd_pos hρ
    (hZpos i hji).le (fun l hil => hZpos l (hji.trans hil.le)) hZratio hKsd_big hReL hLK
  have habsRe : |((Y.point (T.input z)).1.2 - (c₀ : ℂ) * (Y.point (T.input z)).1.1).re| ≤
      (∑ l, |mixedDetuningCoeff A c₀ l| * |(Z l).re|) + KH := by
    rw [hRe_H]
    have h1 : |∑ l, mixedDetuningCoeff A c₀ l * (Z l).re| ≤
        ∑ l, |mixedDetuningCoeff A c₀ l| * |(Z l).re| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl (fun l _ => abs_mul _ _)
    have h2 : |((Y.clock 1).value w - (c₀ : ℂ) * (Y.clock 0).value w).re| ≤ KH :=
      (Complex.abs_re_le_norm _).trans ho_norm
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hthird := sep_third_final X.passage.ratioRadius
    (((Y.point (T.input z)).1.2 - (c₀ : ℂ) * (Y.point (T.input z)).1.1).re)
    ((Y.point (T.input z)).1.1).re (∑ l, |mixedDetuningCoeff A c₀ l| * |(Z l).re|) KH K₀ M₂
    hρ habsRe hS_final hM₂_lt hρM₂
  have hLnorm_pos : 0 < ‖(Y.point (T.input z)).1.1‖ := by
    have hpos' : 0 < X.passage.ratioRadius * ‖(Y.point (T.input z)).1.1‖ :=
      lt_of_le_of_lt (norm_nonneg _) hratio_lt
    exact (mul_pos_iff_of_pos_left hρ).mp hpos'
  have hLne : (Y.point (T.input z)).1.1 ≠ 0 := norm_pos_iff.mp hLnorm_pos
  have hratio_final : ‖(Y.point (T.input z)).1.2 / (Y.point (T.input z)).1.1 - (c₀ : ℂ)‖ <
      X.passage.ratioRadius := by
    have hVL : (Y.point (T.input z)).1.2 / (Y.point (T.input z)).1.1 - (c₀ : ℂ) =
        ((Y.point (T.input z)).1.2 - (c₀ : ℂ) * (Y.point (T.input z)).1.1) /
          (Y.point (T.input z)).1.1 := by
      field_simp
    rw [hVL, norm_div, div_lt_iff₀ hLnorm_pos]
    exact hratio_lt
  refine ⟨?_, ?_, ?_⟩
  · show complexOrdinaryPart (T.input z) ∈
      (X.baseData.restrict X.radius X.radius_pos).ordinaryDomain
    rw [h_ord_eq]
    exact hz_box.1.1
  · show ((X.baseData.restrict X.radius X.radius_pos).point (T.input z)).1 ∈
      mixedComparableDomain c₀ X.passage.threshold X.passage.slope X.passage.ratioRadius
    exact ⟨hsecL', hratio_final, hthird⟩
  · show ((X.baseData.restrict X.radius X.radius_pos).point (T.input z)).2 ∈
      mixedCoefficientBox S (5 / 4 * (mixedTreeSize G).amplitude)
        (5 / 4 * (mixedTreeSize G).inputRadius) (5 / 4 * (mixedTreeSize G).parameterRadius)
    rw [MixedChartData.restrict_point]
    change (mixedComplexLayout C (fun j => (X.baseData.bounded j).value
      (complexOrdinaryPart (T.input z)))).2 ∈ _
    rw [h_ord_eq]
    have h_box_val : (mixedComplexLayout C (fun j => (X.baseData.bounded j).value
        (T.ordinary.value z))).2 ∈
        mixedCoefficientBox S (mixedTreeSize G).amplitude (mixedTreeSize G).inputRadius
          (mixedTreeSize G).parameterRadius :=
      hz_box.2
    exact mixedCoefficientBox_mono (mixedTreeSize G).amplitude_positive
      (mixedTreeSize G).input_positive (mixedTreeSize G).parameter_positive h_box_val

end MixedSeparatedChart

end Hilbert16.MixedLayers
