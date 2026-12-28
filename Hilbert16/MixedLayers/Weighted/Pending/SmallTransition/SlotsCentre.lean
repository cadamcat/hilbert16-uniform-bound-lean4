import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.SmallCentralPassage.Expansion
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
/-!
# Scale facts at far room points of the leading band of the small slope
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem slotsC_clock_box_bound {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 0} {Gt : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g Gt) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius), ∀ c : Fin 2,
      ‖((fastChartData A).clock c).value w‖ ≤ R₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center (2 * κ.radius)
  have hK_compact : IsCompact Kset := isCompact_closedBall center (2 * κ.radius)
  have hK_nonempty : Kset.Nonempty :=
    ⟨center, Metric.mem_closedBall_self (by linarith [κ.radius_pos])⟩
  have hK_ord : Kset ⊆ (fastChartData A).ordinaryDomain := by
    intro w hw
    apply κ.ball_inside
    exact Metric.mem_ball.mpr
      (lt_of_le_of_lt (Metric.mem_closedBall.mp hw) (by linarith [κ.radius_pos]))
  have hbound_c : ∀ c : Fin 2, ∃ Bc : ℝ, ∀ w ∈ Kset,
      ‖((fastChartData A).clock c).value w‖ ≤ Bc := by
    intro c
    have hK_dom : Kset ⊆ ((fastChartData A).clock c).domain := by
      intro w hw
      have hord := hK_ord hw
      match c with
      | ⟨0, _⟩ => exact hord.1.1.2
      | ⟨1, _⟩ => exact hord.1.2
    have hcont : ContinuousOn (fun w => ‖((fastChartData A).clock c).value w‖) Kset :=
      (((fastChartData A).clock c).analytic.continuousOn.mono hK_dom).norm
    obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont
    exact ⟨‖((fastChartData A).clock c).value w₀‖, fun w hw => hw₀ hw⟩
  obtain ⟨B₀, hB₀⟩ := hbound_c 0
  obtain ⟨B₁, hB₁⟩ := hbound_c 1
  refine ⟨max 1 (max B₀ B₁), le_max_left _ _, fun w hw c => ?_⟩
  match c with
  | ⟨0, _⟩ => exact (hB₀ w hw).trans ((le_max_left B₀ B₁).trans (le_max_right 1 _))
  | ⟨1, _⟩ => exact (hB₁ w hw).trans ((le_max_right B₀ B₁).trans (le_max_right 1 _))

private theorem slotsC_sum_leading_split (c : Space m) (lead : Fin m)
    (hlow : ∀ l, l < lead → c l = 0) (Z : Fin m → ℂ) :
    ∑ l : Fin m, (c l : ℂ) * Z l =
      (c lead : ℂ) * Z lead + ∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lead)]
  congr 1
  symm
  apply Finset.sum_subset
  · intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    exact Finset.mem_erase.mpr ⟨hl.ne', Finset.mem_univ l⟩
  · intro l hl hnot
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hlt : l < lead := lt_of_le_of_ne (le_of_not_gt hnot) hl
    simp [hlow l hlt]

private theorem slotsC_clock_norm_approx {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j lead : Fin m} {z : ℂ} (hj : j ≤ lead)
    (hz : z ∈ (G.room sign j).domain) (herr : G.error.value z.re ≤ 1)
    {c : Space m} (hlead_pos : 0 < c lead) (hlow : ∀ l, l < lead → c l = 0)
    {rem : ℂ} {R₀ : ℝ} (hrem : ‖rem‖ ≤ R₀)
    (hlog_lead : 1 + Real.log (max 1 (64 * R₀ / c lead)) ≤ P.referenceLog lead z.re)
    (hgap : ∀ l : Fin m, lead < l →
      2 + Real.log (max 1 (64 * (∑ q : Fin m, |c q|) / c lead)) ≤
        P.referenceLog lead z.re - P.referenceLog l z.re) :
    ‖(∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem) -
        (c lead : ℂ) * (G.determination sign j).scale lead z‖ ≤
      (1 / 32 : ℝ) * ‖(c lead : ℂ) * (G.determination sign j).scale lead z‖ := by
  let B := G.determination sign j
  let u := z.re
  let Z : Fin m → ℂ := fun l => B.scale l z
  have hlead_norm : ‖(c lead : ℂ) * Z lead‖ = c lead * ‖Z lead‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlead_pos.le]
  have hZlead_norm : ‖Z lead‖ = Real.exp ((B.logarithm lead z).re) := by
    simp [Z, BandDetermination.scale, Complex.norm_exp]
  have hang_lead := G.angular_real sign j lead z hj hz
  have hre_lead_lower : P.referenceLog lead u - 1 ≤ (B.logarithm lead z).re := by
    have h1 := (abs_le.mp hang_lead).1
    linarith
  have hrem_bound : ‖rem‖ ≤ (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
    have hmax_pos : 0 < max 1 (64 * R₀ / c lead) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hexp_le : max 1 (64 * R₀ / c lead) ≤ ‖Z lead‖ := by
      rw [hZlead_norm, ← Real.exp_log hmax_pos]
      exact Real.exp_le_exp.mpr (by linarith [hlog_lead, hre_lead_lower])
    have hdiv_le : 64 * R₀ / c lead ≤ ‖Z lead‖ := (le_max_right _ _).trans hexp_le
    have hmul : 64 * R₀ ≤ c lead * ‖Z lead‖ := by
      have := (div_le_iff₀ hlead_pos).mp hdiv_le
      linarith
    linarith
  let Sc : ℝ := ∑ q : Fin m, |c q|
  have hSc_pos : 0 < Sc := by
    have hle : |c lead| ≤ Sc :=
      Finset.single_le_sum (fun q _ => abs_nonneg (c q)) (Finset.mem_univ lead)
    linarith [abs_of_pos hlead_pos]
  have hlater_term : ∀ l ∈ Finset.univ.filter (lead < ·),
      ‖(c l : ℂ) * Z l‖ ≤ |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
    intro l hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    have hjl : j ≤ l := hj.trans hl.le
    have hang_l := G.angular_real sign j l z hjl hz
    have hre_l_upper : (B.logarithm l z).re ≤ P.referenceLog l u + 1 := by
      have h2 := (abs_le.mp hang_l).2
      linarith
    have hgap_l := hgap l hl
    have hmax_pos : 0 < max 1 (64 * Sc / c lead) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hre_ineq : (B.logarithm l z).re + Real.log (max 1 (64 * Sc / c lead)) ≤
        (B.logarithm lead z).re := by
      linarith
    have hexp_ineq : ‖Z l‖ * max 1 (64 * Sc / c lead) ≤ ‖Z lead‖ := by
      have hZl_norm : ‖Z l‖ = Real.exp ((B.logarithm l z).re) := by
        simp [Z, BandDetermination.scale, Complex.norm_exp]
      rw [hZl_norm, hZlead_norm, ← Real.exp_log hmax_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr hre_ineq
    have hZl_mul : ‖Z l‖ * (64 * Sc / c lead) ≤ ‖Z lead‖ := by
      calc
        ‖Z l‖ * (64 * Sc / c lead) ≤ ‖Z l‖ * max 1 (64 * Sc / c lead) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)
        _ ≤ ‖Z lead‖ := hexp_ineq
    have hZl_bound : ‖Z l‖ ≤ (c lead / (64 * Sc)) * ‖Z lead‖ := by
      have hpos : 0 < 64 * Sc / c lead := by positivity
      have h1 : ‖Z l‖ ≤ ‖Z lead‖ / (64 * Sc / c lead) := (le_div_iff₀ hpos).mpr hZl_mul
      have h2 : ‖Z lead‖ / (64 * Sc / c lead) = (c lead / (64 * Sc)) * ‖Z lead‖ := by
        field_simp
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hZl_bound (abs_nonneg _)
  have hlater_sum : ‖∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l‖ ≤
      (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
    calc
      ‖∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l‖ ≤
          ∑ l ∈ Finset.univ.filter (lead < ·), ‖(c l : ℂ) * Z l‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.univ.filter (lead < ·), |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) :=
          Finset.sum_le_sum hlater_term
      _ ≤ ∑ l : Fin m, |c l| * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
          apply Finset.sum_le_univ_sum_of_nonneg
          intro l
          exact mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))
      _ = Sc * ((c lead / (64 * Sc)) * ‖Z lead‖) := by
          dsimp [Sc]
          rw [Finset.sum_mul]
      _ = (1 / 64 : ℝ) * (c lead * ‖Z lead‖) := by
          have : Sc ≠ 0 := hSc_pos.ne'
          field_simp
  have hsplit : (∑ l : Fin m, (c l : ℂ) * Z l + rem) - (c lead : ℂ) * Z lead =
      (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l) + rem := by
    rw [slotsC_sum_leading_split c lead hlow Z]
    ring
  change ‖(∑ l : Fin m, (c l : ℂ) * Z l + rem) - (c lead : ℂ) * Z lead‖ ≤
    (1 / 32 : ℝ) * ‖(c lead : ℂ) * Z lead‖
  rw [hsplit, hlead_norm]
  linarith [norm_add_le (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l) rem,
    hlater_sum, hrem_bound]

/-- The leading scale of a clock is at most twice the clock's modulus over its leading coefficient, once the
clock's ordinary part is bounded and the nodes after the leading one are far apart in logarithm. -/
private theorem slotsC_lead_bound {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j lead : Fin m} {z : ℂ} (hj : j ≤ lead)
    (hz : z ∈ (G.room sign j).domain) (herr : G.error.value z.re ≤ 1)
    {c : Space m} (hlead_pos : 0 < c lead) (hlow : ∀ l, l < lead → c l = 0)
    {rem : ℂ} {R₀ : ℝ} (hrem : ‖rem‖ ≤ R₀)
    (hlog_lead : 1 + Real.log (max 1 (64 * R₀ / c lead)) ≤ P.referenceLog lead z.re)
    (hgap : ∀ l : Fin m, lead < l →
      2 + Real.log (max 1 (64 * (∑ q : Fin m, |c q|) / c lead)) ≤
        P.referenceLog lead z.re - P.referenceLog l z.re) :
    c lead * ‖(G.determination sign j).scale lead z‖ ≤
      2 * ‖∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem‖ := by
  have h := slotsC_clock_norm_approx G hj hz herr hlead_pos hlow hrem hlog_lead hgap
  have hn : ‖(c lead : ℂ) * (G.determination sign j).scale lead z‖ =
      c lead * ‖(G.determination sign j).scale lead z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlead_pos.le]
  have htri : ‖(c lead : ℂ) * (G.determination sign j).scale lead z‖ ≤
      ‖∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem‖ +
        ‖(∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem) -
          (c lead : ℂ) * (G.determination sign j).scale lead z‖ := by
    calc ‖(c lead : ℂ) * (G.determination sign j).scale lead z‖
        = ‖(∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem) -
            ((∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem) -
              (c lead : ℂ) * (G.determination sign j).scale lead z)‖ := by
          congr 1
          ring
      _ ≤ _ := norm_sub_le _ _
  have hnn := norm_nonneg (∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z + rem)
  rw [hn] at htri
  linarith

/-- At far ready room points of the band of the leading node `i` of `L`, the scales from `i` on are nonzero, have
logarithms at least `X` and pairwise logarithmic gaps at least `X`, and the leading scales of both clocks are at most
twice the clock over its leading coefficient. Source: `08-mixed.tex:100–127,105–111`; `02-flags.tex:602–618`. -/
theorem small_slot_scales_of_room {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (X : ℝ) :
    ∀ (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ) (εm : VanishingModulus),
      ∃ (H : RateThreshold m),
        (∀ e ∈ H.comparisons, ChartComparison e) ∧
          ∀ (T : PacketTest F n b W),
            (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
              ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                T.geometry.constant ≤ M →
                  T.geometry.bufferPower ≤ pw →
                    T.geometry.polylogPower ≤ pw →
                      (∀ (u : ℝ), T.geometry.error.value u ≤ εm.value u) →
                        ∀ (sign : Bool), ∀ z ∈ (T.geometry.room sign (g.leadingNode 0)).domain,
                          H.Ready T.path z.re →
                            (∀ l : Fin m, g.leadingNode 0 ≤ l → flagScales (fastExtension D) (T.input z) l ≠ 0) ∧
                            (∀ l : Fin m, g.leadingNode 0 ≤ l →
                              X ≤ Real.log ‖flagScales (fastExtension D) (T.input z) l‖) ∧
                            (∀ l l' : Fin m, g.leadingNode 0 ≤ l → l < l' →
                              X + Real.log ‖flagScales (fastExtension D) (T.input z) l'‖ ≤
                                Real.log ‖flagScales (fastExtension D) (T.input z) l‖) ∧
                            g.leadingCoeff 1 * ‖flagScales (fastExtension D) (T.input z) (g.leadingNode 1)‖ ≤
                              2 * ‖((fastChartData A).point (T.input z)).1.2‖ ∧
                            g.leadingCoeff 0 * ‖flagScales (fastExtension D) (T.input z) (g.leadingNode 0)‖ ≤
                              2 * ‖((fastChartData A).point (T.input z)).1.1‖ := by
  intro W M pw εm
  let i : Fin m := g.leadingNode 0
  let n₀ : Fin m := g.leadingNode 1
  have hi_lt_n : i < n₀ := by
    simpa [i, n₀, otherMixedClock] using g.dominant_earlier
  have hi_le_n : i ≤ n₀ := hi_lt_n.le
  have hm : 0 < m := i.pos
  let last : Fin m := ⟨m - 1, by omega⟩
  let c₀ : Space m := g.clockRow 1
  let c₁ : Space m := g.clockRow 0
  let A₀ : ℝ := c₀ n₀
  let A₁ : ℝ := c₁ i
  have hA₀_pos : 0 < A₀ := g.leading_pos 1
  have hA₁_pos : 0 < A₁ := g.leading_pos 0
  have hlow₀ : ∀ l, l < n₀ → c₀ l = 0 := g.leading_before 1
  have hlow₁ : ∀ l, l < i → c₁ l = 0 := g.leading_before 0
  obtain ⟨R₀, hR₀1, hR₀⟩ := slotsC_clock_box_bound κ
  let Sc₀ : ℝ := ∑ q : Fin m, |c₀ q|
  let Sc₁ : ℝ := ∑ q : Fin m, |c₁ q|
  let X₁ : ℝ := |X| + 4 + Real.log (max 1 (64 * R₀ / A₀)) + Real.log (max 1 (64 * R₀ / A₁)) +
    Real.log (max 1 (64 * Sc₀ / A₀)) + Real.log (max 1 (64 * Sc₁ / A₁))
  have hX₁def : X₁ = |X| + 4 + Real.log (max 1 (64 * R₀ / A₀)) + Real.log (max 1 (64 * R₀ / A₁)) +
      Real.log (max 1 (64 * Sc₀ / A₀)) + Real.log (max 1 (64 * Sc₁ / A₁)) := rfl
  have hL₀ : 0 ≤ Real.log (max 1 (64 * R₀ / A₀)) := Real.log_nonneg (le_max_left _ _)
  have hL₁ : 0 ≤ Real.log (max 1 (64 * R₀ / A₁)) := Real.log_nonneg (le_max_left _ _)
  have hS₀ : 0 ≤ Real.log (max 1 (64 * Sc₀ / A₀)) := Real.log_nonneg (le_max_left _ _)
  have hS₁ : 0 ≤ Real.log (max 1 (64 * Sc₁ / A₁)) := Real.log_nonneg (le_max_left _ _)
  have habs : 0 ≤ |X| := abs_nonneg X
  have hXabs : X ≤ |X| := le_abs_self X
  have hvan : ∀ᶠ u : ℝ in atTop, εm.value u < 1 / 4 :=
    εm.tends_zero.eventually (isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hvan
  let H_logs : RateThreshold m :=
    ⟨(RateExpression.logarithm last, Real.exp u₀) ::
      (List.finRange m).map (fun l => (RateExpression.logarithm l, X₁))⟩
  let H_gap : RateThreshold m := ⟨allGapComparisons m X₁⟩
  refine ⟨thresholdJoin H_logs H_gap, thresholdJoin_comparisons ?_ ?_, ?_⟩
  · intro e he
    simp only [H_logs, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at he
    rcases he with rfl | ⟨l, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inl ⟨l, rfl⟩
  · intro e he
    change e ∈ allGapComparisons m X₁ at he
    obtain ⟨a, b, hab, rfl⟩ := mem_allGapComparisons.mp he
    exact Or.inr ⟨a, b, hab, rfl⟩
  intro T hbox hrooms _ _ _ herr sign z hz hready
  rw [ready_thresholdJoin] at hready
  obtain ⟨hr_logs, hr_gap⟩ := hready
  have hz_i : z ∈ (T.geometry.room sign i).domain := hz
  let B := T.geometry.determination sign i
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign i z hz_i
  have hscale_eq : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz_i hbg l
  have hnorm : ∀ l, ‖B.scale l z‖ = Real.exp ((B.logarithm l z).re) := by
    intro l
    simp [BandDetermination.scale, Complex.norm_exp]
  have hcommon : T.geometry.commonStart < z.re := by
    rw [← T.geometry.common_start sign i]
    exact hz_i.1
  have hpathstart : T.path.start < z.re := lt_of_le_of_lt T.geometry.path_start hcommon
  have hlast_eq : T.path.smallestNode = last := by
    apply Fin.ext
    have := T.path.smallest_last
    dsimp [last]
    omega
  have hready_last : Real.exp u₀ ≤ T.path.referenceLog last z.re :=
    hr_logs (RateExpression.logarithm last, Real.exp u₀) (by simp [H_logs])
  rw [← hlast_eq, T.path.smallest_log z.re hpathstart] at hready_last
  have hu₀_le : u₀ ≤ z.re := Real.exp_le_exp.mp hready_last
  have herror : T.geometry.error.value z.re ≤ 1 / 4 :=
    (herr z.re).trans (hu₀ z.re hu₀_le).le
  have herror_one : T.geometry.error.value z.re ≤ 1 := herror.trans (by norm_num)
  have hlogs : ∀ l : Fin m, X₁ ≤ T.path.referenceLog l z.re := fun l =>
    hr_logs (RateExpression.logarithm l, X₁)
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩))
  have hgap_all : ∀ a b : Fin m, a < b →
      X₁ ≤ T.path.referenceLog a z.re - T.path.referenceLog b z.re := by
    intro a b hab
    have hmem : (gapExpression a b, X₁) ∈ H_gap.comparisons :=
      mem_allGapComparisons.mpr ⟨a, b, hab, rfl⟩
    have heval := hr_gap _ hmem
    change X₁ ≤ T.path.referenceLog a z.re + -1 * T.path.referenceLog b z.re at heval
    linarith
  have hang : ∀ l : Fin m, i ≤ l →
      |(B.logarithm l z).re - T.path.referenceLog l z.re| ≤ 1 / 4 :=
    fun l hl => (T.geometry.angular_real sign i l z hl hz_i).trans herror
  let L_clk : ℂ := ((fastChartData A).point (T.input z)).1.2
  let W_clk : ℂ := ((fastChartData A).point (T.input z)).1.1
  let rem₀ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  have hL_clk_eq : L_clk = ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z + rem₀ := by
    dsimp [L_clk, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscale_eq l]
    rfl
  have hW_clk_eq : W_clk = ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z + rem₁ := by
    dsimp [W_clk, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscale_eq l]
    rfl
  have hw_box : T.ordinary.value z ∈ κ.box := hbox sign i z hz_i
  have hw_cb2 : T.ordinary.value z ∈ Metric.closedBall (fun j => (b j : ℂ)) (2 * κ.radius) :=
    Metric.ball_subset_closedBall
      (Metric.ball_subset_ball (by linarith [κ.radius_pos]) (κ.box_sub hw_box).2)
  have hrem₀_norm : ‖rem₀‖ ≤ R₀ := hR₀ _ hw_cb2 1
  have hrem₁_norm : ‖rem₁‖ ≤ R₀ := hR₀ _ hw_cb2 0
  have hlog_n : 1 + Real.log (max 1 (64 * R₀ / A₀)) ≤ T.path.referenceLog n₀ z.re := by
    linarith [hlogs n₀]
  have hlog_i : 1 + Real.log (max 1 (64 * R₀ / A₁)) ≤ T.path.referenceLog i z.re := by
    linarith [hlogs i]
  have hgap_n : ∀ l : Fin m, n₀ < l →
      2 + Real.log (max 1 (64 * Sc₀ / A₀)) ≤
        T.path.referenceLog n₀ z.re - T.path.referenceLog l z.re := by
    intro l hl
    linarith [hgap_all n₀ l hl]
  have hgap_i : ∀ l : Fin m, i < l →
      2 + Real.log (max 1 (64 * Sc₁ / A₁)) ≤
        T.path.referenceLog i z.re - T.path.referenceLog l z.re := by
    intro l hl
    linarith [hgap_all i l hl]
  have hclk₀ : A₀ * ‖B.scale n₀ z‖ ≤ 2 * ‖L_clk‖ := by
    rw [hL_clk_eq]
    exact slotsC_lead_bound (c := c₀) T.geometry hi_le_n hz_i herror_one hA₀_pos hlow₀
      hrem₀_norm hlog_n hgap_n
  have hclk₁ : A₁ * ‖B.scale i z‖ ≤ 2 * ‖W_clk‖ := by
    rw [hW_clk_eq]
    exact slotsC_lead_bound (c := c₁) T.geometry (le_refl i) hz_i herror_one hA₁_pos hlow₁
      hrem₁_norm hlog_i hgap_i
  refine ⟨fun l hl => ?_, fun l hl => ?_, fun l l' hl hll' => ?_, ?_, ?_⟩
  · rw [hscale_eq]
    exact norm_pos_iff.mp (by rw [hnorm]; exact Real.exp_pos _)
  · simp only [hscale_eq, hnorm, Real.log_exp]
    obtain ⟨h1a, _⟩ := abs_le.mp (hang l hl)
    linarith [hlogs l]
  · simp only [hscale_eq, hnorm, Real.log_exp]
    obtain ⟨h1a, h1b⟩ := abs_le.mp (hang l hl)
    obtain ⟨h2a, h2b⟩ := abs_le.mp (hang l' (le_trans hl hll'.le))
    linarith [hgap_all l l' hll']
  · rw [hscale_eq]
    exact hclk₀
  · rw [hscale_eq]
    exact hclk₁

end Hilbert16.MixedLayers
