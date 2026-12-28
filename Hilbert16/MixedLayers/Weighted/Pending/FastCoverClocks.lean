import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastCentralPassage.Expansion
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.MixedLayers.UnbalancedGeometryDefs
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.FastSlotDefs
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private lemma exp_ge_mul_pow_eventually (q : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B * x ^ q ≤ Real.exp x := by
  have hpow := Real.tendsto_exp_div_pow_atTop q
  obtain ⟨x₁, hx₁⟩ := Filter.eventually_atTop.1 (hpow.eventually_ge_atTop B)
  refine ⟨max x₁ 1, le_max_right _ _, fun x hx => ?_⟩
  have hx₁x : x₁ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
  have hxpow_pos : 0 < x ^ q := pow_pos (by linarith) q
  exact (le_div_iff₀ hxpow_pos).1 (hx₁ x hx₁x)

private lemma fastClock_growth (a b R₀ T₁ K₁ : ℝ) (p : ℕ)
    (ha : 0 < a) (hb : 0 ≤ b) (hR₀ : 1 ≤ R₀) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X,
      T₁ < a * Real.exp x / (1 + x) ^ p - R₀ ∧
        max K₁ 0 * (x + Real.log (b + R₀) + 1) < a * Real.exp x / (1 + x) ^ p - R₀ := by
  let Kplus := max K₁ 0
  let B := ((Kplus + 1) * (2 : ℝ) ^ p) / a
  obtain ⟨x₀, hx₀, hlarge⟩ := exp_ge_mul_pow_eventually (p + 1) B
  let X := max x₀ (max 1 (max (T₁ + R₀ + 1)
    (Kplus * (Real.log (b + R₀) + 1) + R₀ + 1)))
  have hBpos : 0 < B := by dsimp [B, Kplus]; positivity
  have hlog_arg : 0 < b + R₀ := by linarith
  have hlog_nonneg : 0 ≤ Real.log (b + R₀) :=
    Real.log_nonneg (by linarith)
  have hX1 : 1 ≤ X := (le_max_left 1 _).trans (le_max_right x₀ _)
  refine ⟨X, hX1, ?_⟩
  intro x hx
  have hx₀x : x₀ ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_left 1 _).trans ((le_max_right x₀ _).trans hx)
  have hxt : T₁ + R₀ + 1 ≤ x :=
    ((le_max_left _ _).trans (le_max_right 1 _)).trans ((le_max_right x₀ _).trans hx)
  have hxk : Kplus * (Real.log (b + R₀) + 1) + R₀ + 1 ≤ x :=
    ((le_max_right _ _).trans (le_max_right 1 _)).trans ((le_max_right x₀ _).trans hx)
  have hpow_den : (1 + x) ^ p ≤ (2 * x) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  have hratio : B * (x / (2 : ℝ) ^ p) ≤ Real.exp x / (1 + x) ^ p := by
    apply (le_div_iff₀ (pow_pos (by linarith) p)).2
    have hratio_pow : x / (2 : ℝ) ^ p * (1 + x) ^ p ≤ x ^ (p + 1) := by
      calc
        x / (2 : ℝ) ^ p * (1 + x) ^ p ≤ x / (2 : ℝ) ^ p * (2 * x) ^ p :=
          mul_le_mul_of_nonneg_left hpow_den (div_nonneg (by linarith) (by positivity))
        _ = x ^ (p + 1) := by
          rw [mul_pow]
          field_simp
          <;> ring_nf
    calc
      B * (x / (2 : ℝ) ^ p) * (1 + x) ^ p =
          B * (x / (2 : ℝ) ^ p * (1 + x) ^ p) := by ring
      _ ≤ B * x ^ (p + 1) := mul_le_mul_of_nonneg_left hratio_pow hBpos.le
      _ ≤ Real.exp x := hlarge x hx₀x
  have hlinear : (Kplus + 1) * x ≤ a * (Real.exp x / (1 + x) ^ p) := by
    calc
      (Kplus + 1) * x = a * (B * (x / (2 : ℝ) ^ p)) := by
        dsimp [B]
        field_simp [ha.ne']
        <;> ring_nf
      _ ≤ a * (Real.exp x / (1 + x) ^ p) := mul_le_mul_of_nonneg_left hratio ha.le
  have hlinear' : (Kplus + 1) * x ≤ a * Real.exp x / (1 + x) ^ p := by
    calc
      (Kplus + 1) * x ≤ a * (Real.exp x / (1 + x) ^ p) := hlinear
      _ = a * Real.exp x / (1 + x) ^ p := by ring
  have hbase : (Kplus + 1) * x - R₀ ≤ a * Real.exp x / (1 + x) ^ p - R₀ := by
    linarith
  constructor
  · have hle : T₁ + R₀ + 1 ≤ (Kplus + 1) * x := by
      have hK : 1 ≤ Kplus + 1 := by
        have hKplus : 0 ≤ Kplus := by dsimp [Kplus]; exact le_max_right _ _
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hK (show 0 ≤ x by linarith)]
    linarith
  · have hle : Kplus * (x + Real.log (b + R₀) + 1) + R₀ + 1 ≤ (Kplus + 1) * x := by
      have hK : 0 ≤ Kplus := by dsimp [Kplus]; exact le_max_right _ _
      nlinarith [hlog_nonneg]
    linarith

private lemma exists_fast_clock_box_bound {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w ∈ κ.box, ∀ c : Fin 2,
      ‖((fastChartData A).clock c).value w‖ ≤ R₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center κ.radius
  have hK_compact : IsCompact Kset := isCompact_closedBall center κ.radius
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
      fin_cases c
      · exact hord.1.1.2
      · exact hord.1.2
    have hcont : ContinuousOn (fun w => ‖((fastChartData A).clock c).value w‖) Kset :=
      (((fastChartData A).clock c).analytic.continuousOn.mono hK_dom).norm
    obtain ⟨w₀, _, hw₀⟩ := hK_compact.exists_isMaxOn ⟨center, Metric.mem_closedBall_self (le_of_lt κ.radius_pos)⟩ hcont
    exact ⟨‖((fastChartData A).clock c).value w₀‖, fun w hw => hw₀ hw⟩
  obtain ⟨B₀, hB₀⟩ := hbound_c 0
  obtain ⟨B₁, hB₁⟩ := hbound_c 1
  refine ⟨max 1 (max B₀ B₁), le_max_left _ _, fun w hw c => ?_⟩
  have hwK : w ∈ Kset := Metric.ball_subset_closedBall (κ.box_sub hw).2
  fin_cases c
  · exact (hB₀ w hwK).trans ((le_max_left B₀ B₁).trans (le_max_right 1 _))
  · exact (hB₁ w hwK).trans ((le_max_right B₀ B₁).trans (le_max_right 1 _))

private def fastLaterGapComparisons (m : ℕ) (i : Fin m) : List (RateExpression m × ℝ) :=
  ((List.finRange m).filter (fun l => decide (i < l))).map (fun l => (gapExpression i l, 0))

private lemma fastLaterGapComparisons_chart {i : Fin m} :
    ∀ e ∈ fastLaterGapComparisons m i, ChartComparison e := by
  intro e he
  simp only [fastLaterGapComparisons, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and] at he
  obtain ⟨l, hil, rfl⟩ := he
  exact Or.inr ⟨i, l, hil, rfl⟩

private lemma fastReady_laterGaps {P : FreePath F} {i : Fin m}
    {u : ℝ} (h : (⟨fastLaterGapComparisons m i⟩ : RateThreshold m).Ready P u) :
    ∀ l : Fin m, i < l → P.referenceLog l u ≤ P.referenceLog i u := by
  intro l hil
  have hmem : (gapExpression i l, 0) ∈ fastLaterGapComparisons m i := by
    simp only [fastLaterGapComparisons, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and]
    exact ⟨l, hil, rfl⟩
  have heval := h (gapExpression i l, 0) hmem
  change 0 ≤ P.referenceLog i u + -1 * P.referenceLog l u at heval
  linarith

private lemma fastPrimaryNormBound {R : PacketRequest m n k b}
    (T : PacketTest F n b R) {sign : Bool} {j : Fin m} {z : ℂ}
    (i : Fin m) (c : Space m) (hlow : ∀ l, l < i → c l = 0)
    (hji : j ≤ i) (hz : z ∈ (T.geometry.room sign j).domain)
    (herr : T.geometry.error.value z.re ≤ 1)
    (hgap : ∀ l, i < l → T.path.referenceLog l z.re ≤ T.path.referenceLog i z.re) :
    ‖∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z‖ ≤
      (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by
  let B := T.geometry.determination sign j
  let x := T.path.referenceLog i z.re
  have hterm : ∀ l : Fin m, ‖(c l : ℂ) * B.scale l z‖ ≤
      |c l| * (Real.exp 1 * T.path.scale i z.re) := by
    intro l
    by_cases hli : l < i
    · simp [hlow l hli]
    · have hil : i ≤ l := le_of_not_gt hli
      have hlog_le : T.path.referenceLog l z.re ≤ x := by
        by_cases hilt : i < l
        · exact hgap l hilt
        · have heq : l = i := Fin.le_antisymm (le_of_not_gt hilt) hil
          subst l
          rfl
      have hangle := T.geometry.angular_real sign j l z (hji.trans hil) hz
      have hre : (B.logarithm l z).re ≤ x + 1 := by
        have h := (abs_le.mp hangle).2
        linarith
      have hscale : ‖B.scale l z‖ ≤ Real.exp 1 * T.path.scale i z.re := by
        calc
          ‖B.scale l z‖ = Real.exp (B.logarithm l z).re := by
            simp [BandDetermination.scale, Complex.norm_exp]
          _ ≤ Real.exp (x + 1) := Real.exp_le_exp.mpr hre
          _ = Real.exp 1 * T.path.scale i z.re := by
            rw [Real.exp_add, FreePath.scale]
            ring
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hscale (abs_nonneg _)
  calc
    ‖∑ l, (c l : ℂ) * B.scale l z‖ ≤ ∑ l, ‖(c l : ℂ) * B.scale l z‖ := norm_sum_le _ _
    _ ≤ ∑ l, |c l| * (Real.exp 1 * T.path.scale i z.re) := Finset.sum_le_sum (fun l _ => hterm l)
    _ = (∑ l, |c l|) * (Real.exp 1 * T.path.scale i z.re) := by
      rw [Finset.sum_mul]
    _ = (∑ l, |c l|) * Real.exp 1 * T.path.scale i z.re := by ring

private lemma fastClock_growth_conclusion (q : ℂ) (T₁ K₁ x b R₀ : ℝ)
    (hbound : max T₁ 1 < q.re) (hx : 0 ≤ x) (hb : 0 ≤ b) (hR₀ : 1 ≤ R₀)
    (hnorm : ‖q‖ ≤ b * Real.exp x + R₀)
    (hlarge : max K₁ 0 * (x + Real.log (b + R₀) + 1) < q.re) :
    T₁ < q.re ∧ K₁ * (Real.log ‖q‖ + 1) < q.re := by
  have hqnorm_one : 1 < ‖q‖ := by
    calc
      1 < q.re := lt_of_le_of_lt (le_max_right _ _) hbound
      _ ≤ |q.re| := le_abs_self _
      _ ≤ ‖q‖ := Complex.abs_re_le_norm q
  have hnorm_pos : 0 < ‖q‖ := by linarith
  have hlog_pos : 0 < Real.log ‖q‖ := Real.log_pos hqnorm_one
  have hexp_one : 1 ≤ Real.exp x := Real.one_le_exp_iff.mpr hx
  have hfactor_pos : 0 < b + R₀ := by linarith
  have hfactor : ‖q‖ ≤ (b + R₀) * Real.exp x := by
    have hR₀_nonneg : 0 ≤ R₀ := by linarith
    have hR₀_mul : R₀ ≤ R₀ * Real.exp x := by
      calc
        R₀ = R₀ * 1 := by ring
        _ ≤ R₀ * Real.exp x := mul_le_mul_of_nonneg_left hexp_one hR₀_nonneg
    calc
      ‖q‖ ≤ b * Real.exp x + R₀ := hnorm
      _ ≤ b * Real.exp x + R₀ * Real.exp x := add_le_add (le_rfl) hR₀_mul
      _ = (b + R₀) * Real.exp x := by ring
  have hlog : Real.log ‖q‖ ≤ x + Real.log (b + R₀) := by
    calc
      Real.log ‖q‖ ≤ Real.log ((b + R₀) * Real.exp x) :=
        Real.log_le_log hnorm_pos hfactor
      _ = x + Real.log (b + R₀) := by
        rw [Real.log_mul (ne_of_gt hfactor_pos) (ne_of_gt (Real.exp_pos x)), Real.log_exp]
        ring
  have hlog_add : 0 < Real.log ‖q‖ + 1 := by linarith
  have hmul₁ : K₁ * (Real.log ‖q‖ + 1) ≤ max K₁ 0 * (Real.log ‖q‖ + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_add.le
  have hmul₂ : max K₁ 0 * (Real.log ‖q‖ + 1) ≤
      max K₁ 0 * (x + Real.log (b + R₀) + 1) := by
    apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
    linarith
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hbound,
    lt_of_le_of_lt (hmul₁.trans hmul₂) hlarge⟩

private lemma fastClockSideWeight {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) (c : Fin 2) :
    4 * ∑ l : Fin m, |if l = g.leadingNode c then 0
      else g.clockRow c l / g.clockRow c (g.leadingNode c)| ≤ fastExtraWeight g := by
  classical
  fin_cases c
  · let s : FastSlotIndex g := ⟨.shift, trivial⟩
    have hω : (fastOmega S : ℝ) ≠ 0 := (fastOmega_pos S).ne'
    have hexp : ∀ l : Fin m,
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l =
          (fastOmega S : ℝ) * g.clockRow 0 l := by
      intro l
      simp [s, fastSlotExponent, MixedUnbalancedGeometry.clockRow, otherMixedClock]
    have hterm : ∀ l : Fin m,
        |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
          ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
      intro l
      have hle : |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 (g.leadingNode 0)| := by
        rw [hexp l, hexp (g.leadingNode 0)]
        split_ifs
        · rw [abs_zero]
          positivity
        · rw [abs_div, abs_mul, abs_mul]
          have hr : |g.clockRow 0 (g.leadingNode 0)| ≠ 0 := abs_ne_zero.mpr (g.leading_pos 0).ne'
          have hw : |(fastOmega S : ℝ)| ≠ 0 := abs_ne_zero.mpr hω
          field_simp [hr, hw] <;> nlinarith
      exact hle.trans (Finset.single_le_sum
        (f := fun l' : Fin m =>
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
        (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ _))
    have hsum :
        (∑ l : Fin m, |if l = g.leadingNode 0 then 0
          else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)|) ≤
          ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| :=
      Finset.sum_le_sum (fun l _ => hterm l)
    have hslots :
        (∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|) ≤
          ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'| :=
      Finset.single_le_sum
        (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'|)
        (fun s' _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ s)
    unfold fastExtraWeight
    exact mul_le_mul_of_nonneg_left (hsum.trans hslots) (by norm_num)
  · let s : FastSlotIndex g := ⟨.charge, trivial⟩
    have hexp : ∀ l : Fin m,
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l = g.clockRow 1 l := by
      intro l
      simp [s, fastSlotExponent, fastChargeWeight, MixedUnbalancedGeometry.clockRow]
    have hterm : ∀ l : Fin m,
        |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| := by
      intro l
      have hle : |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 (g.leadingNode 1)| := by
        rw [hexp l, hexp (g.leadingNode 1)]
        split_ifs
        · rw [abs_zero]
          positivity
        · rw [abs_div]
      exact hle.trans (Finset.single_le_sum
        (f := fun l' : Fin m =>
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
        (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ _))
    have hsum :
        (∑ l : Fin m, |if l = g.leadingNode 1 then 0
          else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)|) ≤
          ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| :=
      Finset.sum_le_sum (fun l _ => hterm l)
    have hslots :
        (∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|) ≤
          ∑ s' : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
              |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'| :=
      Finset.single_le_sum
        (f := fun s' : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s'.1 l'|)
        (fun s' _ => Finset.sum_nonneg fun l _ =>
          Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
        (Finset.mem_univ s)
    unfold fastExtraWeight
    exact mul_le_mul_of_nonneg_left (hsum.trans hslots) (by norm_num)

/- Proof sketch. As `layerClock_sector` (`OneRateLayers/Pending/LayerClockSector.lean`), once for each clock. Ordinary part:
`complexOrdinaryPart (T.input z) = T.ordinary.value z ∈ κ.box ⊆ ball germ κ.radius` (`PacketTest.input`, `Fin.append_left`, `κ.box_sub`).
Clock `j ∈ {0, 1}`: `∑ l, c_l Z_l + Y.clock.value (ordinary)` with `c = (A.primary (g.primaryIndex j)).coefficient` (`g.primary_eq`),
leading node `i_j = g.leadingNode j ≥ g.leadingNode 1 ≥` the band `j`, leading coefficient `> 0` (`g.leading_pos`); take `H₁` from
`chart_primary_dominance` for both primaries, then thresholds on the logarithm of `i_j` and on the smallest node (`ε.tends_zero`) as in
`layerClock_sector`: `Re clock_j ≥ (A_j/2) Re Z_{i_j} - K₀ ≥ (A_j/2) e^{L_{i_j}} / (1 + L_{i_j})^p - K₀` (retained buffer) and
`‖clock_0‖ ≤ (Σ |c_l|) e · e^{L_{i_0}} + K₀`, which give `Re > T₁` and `Re clock_0 > K₁ (log ‖clock_0‖ + 1)` once `L_{i_j}` is large. The
remainder bound `K₀` comes from the clock extensions on the closed doubled chart ball (`κ.ball_inside`, compactness). -/
/-- Up to the leading band, far room points of chart-room tests map to clocks with large real parts and the polygon offset room.
Source: `08-mixed.tex:100–127,209–305`. -/
theorem fastCentral_cover_clocks {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) (T₁ K₁ : ℝ) :
    ∀ (W : PacketRequest m n k b),
      2 + fastExtraWeight g ≤ W.minimumSideWeight →
        ∀ (M : ℝ) (p : ℕ) (ε : VanishingModulus),
          ∃ (H : RateThreshold m),
            (∀ e ∈ H.comparisons, ChartComparison e) ∧
              ∀ (T : PacketTest F n b W),
                (∀ (sign : Bool) (j : Fin m), ∀ z ∈ (T.geometry.room sign j).domain, T.ordinary.value z ∈ κ.box) →
                  ChartTestRooms ((fastExtension D).restrict κ.radius κ.radius_pos) T →
                    T.geometry.constant ≤ M →
                      T.geometry.bufferPower ≤ p →
                        T.geometry.polylogPower ≤ p →
                          (∀ (u : ℝ), T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (j : Fin m) (z : ℂ),
                              j ≤ g.leadingNode 1 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                                  complexOrdinaryPart (T.input z) ∈ Metric.ball (fun i => (b i : ℂ)) κ.radius ∧
                                    T₁ < ((fastChartData A).point (T.input z)).1.1.re ∧
                                    T₁ < ((fastChartData A).point (T.input z)).1.2.re ∧
                                    K₁ * (Real.log ‖((fastChartData A).point (T.input z)).1.1‖ + 1) <
                                      ((fastChartData A).point (T.input z)).1.1.re := by
  intro W hW M p ε
  let i₁ : Fin m := g.leadingNode 1
  let i₀ : Fin m := g.leadingNode 0
  let c₀ : Space m := g.clockRow 0
  let c₁ : Space m := g.clockRow 1
  let A₀ : ℝ := c₀ i₀
  let A₁ : ℝ := c₁ i₁
  have hpos₀ : 0 < A₀ := g.leading_pos 0
  have hpos₁ : 0 < A₁ := g.leading_pos 1
  have hlow₀ : ∀ l, l < i₀ → c₀ l = 0 := g.leading_before 0
  have hlow₁ : ∀ l, l < i₁ → c₁ l = 0 := g.leading_before 1
  have hi₁₀ : i₁ < i₀ := by
    simpa [i₁, i₀, otherMixedClock] using g.dominant_earlier
  have hm : 0 < m := Nat.zero_lt_of_lt i₁.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨R₀, hR₀, hclock_bound⟩ := exists_fast_clock_box_bound κ
  let b₀ : ℝ := (∑ l : Fin m, |c₀ l|) * Real.exp 1
  let b₁ : ℝ := (∑ l : Fin m, |c₁ l|) * Real.exp 1
  have hb₀ : 0 ≤ b₀ := by dsimp [b₀]; positivity
  have hb₁ : 0 ≤ b₁ := by dsimp [b₁]; positivity
  obtain ⟨x₀, hx₀, hgrowth₀⟩ := fastClock_growth (A₀ / 2) b₀ R₀ (max T₁ 1) K₁ p
    (by positivity) hb₀ hR₀
  obtain ⟨x₁, hx₁, hgrowth₁⟩ := fastClock_growth (A₁ / 2) b₁ R₀ (max T₁ 1) K₁ p
    (by positivity) hb₁ hR₀
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, ε.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds zero_lt_one))
  obtain ⟨H₀, hH₀, hdom₀⟩ :=
    chart_primary_dominance_of_start (C := D) c₀ i₀ hpos₀ hlow₀ M p ε
  obtain ⟨H₁, hH₁, hdom₁⟩ :=
    chart_primary_dominance_of_start (C := D) c₁ i₁ hpos₁ hlow₁ M p ε
  let Hlogs : RateThreshold m :=
    ⟨[(.logarithm i₀, x₀), (.logarithm i₁, x₁), (.logarithm last, Real.exp u₁)]⟩
  let Hgap₀ : RateThreshold m := ⟨fastLaterGapComparisons m i₀⟩
  let Hgap₁ : RateThreshold m := ⟨fastLaterGapComparisons m i₁⟩
  let H : RateThreshold m :=
    thresholdJoin H₀ (thresholdJoin H₁ (thresholdJoin Hlogs (thresholdJoin Hgap₀ Hgap₁)))
  have hHlogs : ∀ e ∈ Hlogs.comparisons, ChartComparison e := by
    intro e he
    simp only [Hlogs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl ⟨i₀, rfl⟩
    · exact Or.inl ⟨i₁, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
  have hHchart : ∀ e ∈ H.comparisons, ChartComparison e := by
    exact thresholdJoin_comparisons hH₀
      (thresholdJoin_comparisons hH₁
        (thresholdJoin_comparisons hHlogs
          (thresholdJoin_comparisons fastLaterGapComparisons_chart fastLaterGapComparisons_chart)))
  refine ⟨H, hHchart, ?_⟩
  intro T hbox hrooms hM hbuf hpoly herr sign j z hji hz hr
  let G := T.geometry
  let B := G.determination sign j
  let u := z.re
  have hji₀ : j ≤ i₀ := hji.trans hi₁₀.le
  simp only [H, ready_thresholdJoin] at hr
  rcases hr with ⟨hr₀, hr₁, hrlogs, hrgap₀, hrgap₁⟩
  have hroomstart : (G.room sign j).start < u := hz.1
  have hstart : T.path.start < u := by
    have hcommon : G.commonStart < u := by
      rw [← G.common_start sign j]
      exact hroomstart
    exact lt_of_le_of_lt G.path_start hcommon
  have hready_x₀ : x₀ ≤ T.path.referenceLog i₀ u :=
    hrlogs (.logarithm i₀, x₀) (by simp [Hlogs])
  have hready_x₁ : x₁ ≤ T.path.referenceLog i₁ u :=
    hrlogs (.logarithm i₁, x₁) (by simp [Hlogs])
  have hready_last : Real.exp u₁ ≤ T.path.referenceLog last u :=
    hrlogs (.logarithm last, Real.exp u₁) (by simp [Hlogs])
  have hlast : T.path.smallestNode = last := by
    apply Fin.ext
    simp only [last]
    have hs := T.path.smallest_last
    omega
  rw [← hlast, T.path.smallest_log u hstart, Real.exp_le_exp] at hready_last
  have hu₁_le : u₁ ≤ u := hready_last
  have herr_one : G.error.value u ≤ 1 := (herr u (by rw [← G.common_start sign j]; exact hroomstart.le)).trans (hu₁ u hu₁_le)
  have hgap₀ : ∀ l, i₀ < l → T.path.referenceLog l u ≤ T.path.referenceLog i₀ u :=
    fastReady_laterGaps hrgap₀
  have hgap₁ : ∀ l, i₁ < l → T.path.referenceLog l u ≤ T.path.referenceLog i₁ u :=
    fastReady_laterGaps hrgap₁
  have hside₀ : 2 + 4 * ∑ l : Fin m, |if l = i₀ then 0 else c₀ l / c₀ i₀| ≤ G.sideWeight := by
    have hratio := fastClockSideWeight g 0
    unfold c₀ i₀
    have h0 :
        2 + 4 * ∑ l : Fin m,
          |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
          2 + fastExtraWeight g := by linarith
    exact h0.trans (hW.trans T.side_weight_guard)
  have hside₁ : 2 + 4 * ∑ l : Fin m, |if l = i₁ then 0 else c₁ l / c₁ i₁| ≤ G.sideWeight := by
    have hratio := fastClockSideWeight g 1
    unfold c₁ i₁
    have h1 :
        2 + 4 * ∑ l : Fin m,
          |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          2 + fastExtraWeight g := by linarith
    exact h1.trans (hW.trans T.side_weight_guard)
  have hdom₀' := hdom₀ ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside₀ hM
    hbuf hpoly herr sign j z hji₀ hz hr₀
  have hdom₁' := hdom₁ ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside₁ hM
    hbuf hpoly herr sign j z hji hz hr₁
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign j z hz
  have hscales : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz hbg l
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  let q₀ : ℂ := ((fastChartData A).point (T.input z)).1.1
  let q₁ : ℂ := ((fastChartData A).point (T.input z)).1.2
  let rem₀ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  let S₀ : ℂ := ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z
  let S₁ : ℂ := ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z
  have hq₀ : q₀ = S₀ + rem₀ := by
    dsimp [q₀, S₀, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscales l]
    rfl
  have hq₁ : q₁ = S₁ + rem₁ := by
    dsimp [q₁, S₁, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscales l]
    rfl
  have hwbox : T.ordinary.value z ∈ κ.box := hbox sign j z hz
  have hrem₀_norm : ‖rem₀‖ ≤ R₀ := hclock_bound _ hwbox 0
  have hrem₁_norm : ‖rem₁‖ ≤ R₀ := hclock_bound _ hwbox 1
  let xval₀ := T.path.referenceLog i₀ u
  let xval₁ := T.path.referenceLog i₁ u
  have hxval₀ : 1 ≤ xval₀ := hx₀.trans hready_x₀
  have hxval₁ : 1 ≤ xval₁ := hx₁.trans hready_x₁
  have hpow₀ : (1 + xval₀) ^ G.bufferPower ≤ (1 + xval₀) ^ p :=
    pow_le_pow_right₀ (by linarith) hbuf
  have hpow₁ : (1 + xval₁) ^ G.bufferPower ≤ (1 + xval₁) ^ p :=
    pow_le_pow_right₀ (by linarith) hbuf
  have hscale₀ : Real.exp xval₀ / (1 + xval₀) ^ p ≤ (B.scale i₀ z).re := by
    have hbuf₀ := G.retained_buffer sign j i₀ z hji₀ hz
    have hquot := div_le_div_of_nonneg_left (Real.exp_pos xval₀).le
      (pow_pos (by linarith) _) hpow₀
    have hscale_eq : T.path.scale i₀ u = Real.exp xval₀ := rfl
    rw [hscale_eq] at hbuf₀
    exact hquot.trans hbuf₀
  have hscale₁ : Real.exp xval₁ / (1 + xval₁) ^ p ≤ (B.scale i₁ z).re := by
    have hbuf₁ := G.retained_buffer sign j i₁ z hji hz
    have hquot := div_le_div_of_nonneg_left (Real.exp_pos xval₁).le
      (pow_pos (by linarith) _) hpow₁
    have hscale_eq : T.path.scale i₁ u = Real.exp xval₁ := rfl
    rw [hscale_eq] at hbuf₁
    exact hquot.trans hbuf₁
  have hsum₀_re : (A₀ / 2) * (Real.exp xval₀ / (1 + xval₀) ^ p) ≤ S₀.re := by
    have h1 := mul_le_mul_of_nonneg_left hscale₀ (by positivity : 0 ≤ A₀ / 2)
    exact h1.trans hdom₀'
  have hsum₁_re : (A₁ / 2) * (Real.exp xval₁ / (1 + xval₁) ^ p) ≤ S₁.re := by
    have h1 := mul_le_mul_of_nonneg_left hscale₁ (by positivity : 0 ≤ A₁ / 2)
    exact h1.trans hdom₁'
  have hrem₀_re : -R₀ ≤ rem₀.re :=
    (abs_le.mp ((Complex.abs_re_le_norm rem₀).trans hrem₀_norm)).1
  have hrem₁_re : -R₀ ≤ rem₁.re :=
    (abs_le.mp ((Complex.abs_re_le_norm rem₁).trans hrem₁_norm)).1
  have hq₀_re : (A₀ / 2) * (Real.exp xval₀ / (1 + xval₀) ^ p) - R₀ ≤ q₀.re := by
    rw [hq₀, Complex.add_re]
    linarith
  have hq₁_re : (A₁ / 2) * (Real.exp xval₁ / (1 + xval₁) ^ p) - R₀ ≤ q₁.re := by
    rw [hq₁, Complex.add_re]
    linarith
  have hS₀_norm : ‖S₀‖ ≤ b₀ * Real.exp xval₀ := by
    have h := fastPrimaryNormBound T i₀ c₀ hlow₀ hji₀ hz herr_one hgap₀
    simpa [S₀, b₀, FreePath.scale] using h
  have hS₁_norm : ‖S₁‖ ≤ b₁ * Real.exp xval₁ := by
    have h := fastPrimaryNormBound T i₁ c₁ hlow₁ hji hz herr_one hgap₁
    simpa [S₁, b₁, FreePath.scale] using h
  have hq₀_norm : ‖q₀‖ ≤ b₀ * Real.exp xval₀ + R₀ := by
    rw [hq₀]
    calc
      ‖S₀ + rem₀‖ ≤ ‖S₀‖ + ‖rem₀‖ := norm_add_le _ _
      _ ≤ b₀ * Real.exp xval₀ + R₀ := add_le_add hS₀_norm hrem₀_norm
  have hq₁_norm : ‖q₁‖ ≤ b₁ * Real.exp xval₁ + R₀ := by
    rw [hq₁]
    calc
      ‖S₁ + rem₁‖ ≤ ‖S₁‖ + ‖rem₁‖ := norm_add_le _ _
      _ ≤ b₁ * Real.exp xval₁ + R₀ := add_le_add hS₁_norm hrem₁_norm
  have hgrowth₀_re := (hgrowth₀ xval₀ hready_x₀).1
  have hgrowth₁_re := (hgrowth₁ xval₁ hready_x₁).1
  have hq₀_growth_bound :
      (A₀ / 2) * Real.exp xval₀ / (1 + xval₀) ^ p - R₀ ≤ q₀.re := by
    have h := hq₀_re
    rw [← mul_div_assoc] at h
    exact h
  have hq₁_growth_bound :
      (A₁ / 2) * Real.exp xval₁ / (1 + xval₁) ^ p - R₀ ≤ q₁.re := by
    have h := hq₁_re
    rw [← mul_div_assoc] at h
    exact h
  have hlarge₀ := (hgrowth₀ xval₀ hready_x₀).2.trans_le hq₀_growth_bound
  have hlarge₁ := (hgrowth₁ xval₁ hready_x₁).2.trans_le hq₁_growth_bound
  have hfinish₀ := fastClock_growth_conclusion q₀ T₁ K₁ xval₀ b₀ R₀
    (lt_of_lt_of_le hgrowth₀_re hq₀_growth_bound) (by linarith) hb₀ hR₀ hq₀_norm hlarge₀
  have hfinish₁ := fastClock_growth_conclusion q₁ T₁ K₁ xval₁ b₁ R₀
    (lt_of_lt_of_le hgrowth₁_re hq₁_growth_bound) (by linarith) hb₁ hR₀ hq₁_norm hlarge₁
  refine ⟨?_, hfinish₀.1, hfinish₁.1, hfinish₀.2⟩
  rw [hord_input]
  exact (κ.box_sub hwbox).2

end Hilbert16.MixedLayers
