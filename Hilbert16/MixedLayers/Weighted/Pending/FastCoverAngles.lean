import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartLibrary
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.AngularControlsDomainRestriction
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
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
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

private lemma exp_div_one_add_pow_eventually_ge_local (p : ℕ) (B : ℝ) :
    ∃ x₀ : ℝ, 1 ≤ x₀ ∧ ∀ x ≥ x₀, B ≤ Real.exp x / (1 + x) ^ p := by
  obtain ⟨x₀, hx₀1, hx₀⟩ := exp_ge_mul_pow_eventually p (B * (2 : ℝ) ^ p)
  refine ⟨x₀, hx₀1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := hx₀1.trans hx
  have hden_pos : 0 < (1 + x) ^ p := pow_pos (by linarith) p
  rw [le_div_iff₀ hden_pos]
  have hden_le : (1 + x) ^ p ≤ (2 * x) ^ p :=
    pow_le_pow_left₀ (by linarith) (by linarith) p
  rcases le_or_gt 0 B with hB | hB
  · calc
      B * (1 + x) ^ p ≤ B * (2 * x) ^ p := mul_le_mul_of_nonneg_left hden_le hB
      _ = B * (2 : ℝ) ^ p * x ^ p := by rw [mul_pow]; ring
      _ ≤ Real.exp x := hx₀ x hx
  · have hneg : B * (1 + x) ^ p ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hB.le hden_pos.le
    linarith [Real.exp_pos x]

private lemma exists_clock_box_bound {A : PrimitiveFlagMap (.mixed S C) D}
    {g : MixedUnbalancedGeometry A 1} {Φ : MixedFastChartLibrary S}
    (κ : MixedFastConstants g Φ) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ w ∈ κ.box, ∀ c : Fin 2,
      ‖((fastChartData A).clock c).value w‖ ≤ R₀ := by
  let center : ComplexSpace n := fun j => (b j : ℂ)
  let Kset : Set (ComplexSpace n) := Metric.closedBall center κ.radius
  have hK_compact : IsCompact Kset := isCompact_closedBall center κ.radius
  have hK_nonempty : Kset.Nonempty :=
    ⟨center, Metric.mem_closedBall_self κ.radius_pos.le⟩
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
  have hwK : w ∈ Kset := Metric.ball_subset_closedBall (κ.box_sub hw).2
  match c with
  | ⟨0, _⟩ => exact (hB₀ w hwK).trans ((le_max_left B₀ B₁).trans (le_max_right 1 _))
  | ⟨1, _⟩ => exact (hB₁ w hwK).trans ((le_max_right B₀ B₁).trans (le_max_right 1 _))

private lemma charge_sideWeight_le_fastExtraWeight {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 1) :
    4 * ∑ l : Fin m, |if l = g.leadingNode 1 then 0
      else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤ fastExtraWeight g := by
  let s₁ : FastSlotIndex g := ⟨.charge, trivial⟩
  have hexp : ∀ l : Fin m,
      fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l = g.clockRow 1 l := by
    intro l
    simp [s₁, fastSlotExponent, fastChargeWeight]
  have hterm : ∀ l : Fin m,
      |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
        ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l'| := by
    intro l
    have hle : |if l = g.leadingNode 1 then 0
        else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 (g.leadingNode 1)| := by
      rw [hexp l, hexp (g.leadingNode 1)]
      split_ifs
      · rw [abs_zero]
        positivity
      · rw [abs_div]
    exact hle.trans (Finset.single_le_sum
      (f := fun l' : Fin m =>
        |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l'|)
      (fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ (g.leadingNode 1)))
  have hsum_l : ∑ l : Fin m, |if l = g.leadingNode 1 then 0
      else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
        ∑ l : Fin m, ∑ l' : Fin m,
          |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l| /
            |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l'| :=
    Finset.sum_le_sum (fun l _ => hterm l)
  have hsum_s : (∑ l : Fin m, ∑ l' : Fin m,
      |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l| /
        |fastSlotExponent g (fastOmega S : ℝ) 1 s₁.1 l'|) ≤
      ∑ s : FastSlotIndex g, ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'| :=
    Finset.single_le_sum
      (f := fun s : FastSlotIndex g => ∑ l : Fin m, ∑ l' : Fin m,
        |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l| /
          |fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l'|)
      (fun s _ => Finset.sum_nonneg fun l _ =>
        Finset.sum_nonneg fun l' _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      (Finset.mem_univ s₁)
  unfold fastExtraWeight
  linarith [hsum_l.trans hsum_s]

private def laterGapComparisons (m : ℕ) (a : Fin m) (g₀ : ℝ) : List (RateExpression m × ℝ) :=
  ((List.finRange m).filter (fun b' => decide (a < b'))).map (fun b' => (gapExpression a b', g₀))

private lemma laterGapComparisons_chart {a : Fin m} {g₀ : ℝ} :
    ∀ e ∈ laterGapComparisons m a g₀, ChartComparison e := by
  intro e he
  simp only [laterGapComparisons, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and] at he
  obtain ⟨b', hab, rfl⟩ := he
  exact Or.inr ⟨a, b', hab, rfl⟩

private lemma ready_laterGapComparisons {P : FreePath F} {a : Fin m} {g₀ u : ℝ}
    (h : (⟨laterGapComparisons m a g₀⟩ : RateThreshold m).Ready P u) :
    ∀ b' : Fin m, a < b' → g₀ ≤ P.referenceLog a u - P.referenceLog b' u := by
  intro b' hab
  have hmem : (gapExpression a b', g₀) ∈ laterGapComparisons m a g₀ := by
    simp only [laterGapComparisons, List.mem_map, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and]
    exact ⟨b', hab, rfl⟩
  have heval := h _ hmem
  change g₀ ≤ P.referenceLog a u + -1 * P.referenceLog b' u at heval
  linarith

private lemma sum_leading_split (c : Space m) (lead : Fin m)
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

private lemma clock_norm_approx {P : FreePath F} (G : AngularGeometry P)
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
    rw [sum_leading_split c lead hlow Z]
    ring
  change ‖(∑ l : Fin m, (c l : ℂ) * Z l + rem) - (c lead : ℂ) * Z lead‖ ≤
    (1 / 32 : ℝ) * ‖(c lead : ℂ) * Z lead‖
  rw [hsplit, hlead_norm]
  linarith [norm_add_le (∑ l ∈ Finset.univ.filter (lead < ·), (c l : ℂ) * Z l) rem,
    hlater_sum, hrem_bound]

private lemma positive_cos_phase_bound_local {θ : ℝ} (hcos : 0 < Real.cos θ)
    (hbound : |θ| < 3 * Real.pi / 2) : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  constructor
  · by_contra h
    have hθ : θ ≤ -(Real.pi / 2) := le_of_not_gt h
    have hneg : Real.pi / 2 ≤ -θ := by linarith
    have hup : -θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).1
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hneg hup
    have hp : 0 < Real.cos (-θ) := by simpa only [Real.cos_neg] using hcos
    linarith
  · by_contra h
    have hθ : Real.pi / 2 ≤ θ := le_of_not_gt h
    have hup : θ ≤ Real.pi + Real.pi / 2 := by
      have habs := (abs_lt.mp hbound).2
      linarith
    have hn := Real.cos_nonpos_of_pi_div_two_le_of_le hθ hup
    linarith

private lemma positive_cos_phase_propagates_local {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc (min a b) (max a b)))
    (hcos : ∀ x ∈ Set.Icc (min a b) (max a b), 0 < Real.cos (f x))
    (ha : f a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    f b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  by_cases hab : a ≤ b
  · have hf' : ContinuousOn f (Set.Icc a b) := by
      simpa [min_eq_left hab, max_eq_right hab] using hf
    have hcos' : ∀ x ∈ Set.Icc a b, 0 < Real.cos (f x) := fun x hx =>
      hcos x (by simpa [min_eq_left hab, max_eq_right hab] using hx)
    constructor
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf' ⟨le_of_not_gt h, ha.1.le⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf' ⟨ha.2.le, le_of_not_gt h⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
  · have hba : b ≤ a := (le_total b a).resolve_right hab
    have hf' : ContinuousOn f (Set.Icc b a) := by
      simpa [min_eq_right hba, max_eq_left hba] using hf
    have hcos' : ∀ x ∈ Set.Icc b a, 0 < Real.cos (f x) := fun x hx =>
      hcos x (by simpa [min_eq_right hba, max_eq_left hba] using hx)
    constructor
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hba hf' ⟨le_of_not_gt h, ha.1.le⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx
    · by_contra h
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hba hf' ⟨ha.2.le, le_of_not_gt h⟩
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact lt_irrefl _ hcx

private lemma atHeight_re_cov (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).re = u := by
  simp [atHeight]

private lemma signedHeight_atHeight_cov (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private lemma atHeight_signedHeight_cov (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

private lemma atHeight_mem_band_iff_cov {sign : Bool} (B : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ B.domain ↔ B.start < u ∧ B.lower u < v ∧ v < B.upper u := by
  simp [BandRoom.domain, atHeight_re_cov, signedHeight_atHeight_cov]

private lemma retained_phase_principal {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j kb : Fin m} {z : ℂ} (hjk : j ≤ kb)
    (hz : z ∈ (G.room sign j).domain) (herror : G.error.value z.re ≤ (1 / 4 : ℝ)) :
    ((G.determination sign j).logarithm kb z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let u := z.re
  have hroomstart : (G.room sign j).start < u := hz.1
  have hcommon : G.commonStart < u := by
    rw [← G.common_start sign j]
    exact hroomstart
  have hreference : 1 < P.referenceLog kb u := G.reference_positive sign j kb u hroomstart
  have hratePos : 0 < P.rate kb u :=
    lt_of_lt_of_le (div_pos (by linarith) G.constant_positive)
      (G.real_rate_bounds sign j kb u hroomstart).1
  have hcosRoom (w : ℂ) (hw : w ∈ (G.room sign j).domain) :
      0 < Real.cos ((G.determination sign j).logarithm kb w).im := by
    have hlog := G.reference_positive sign j kb w.re hw.1
    have hden : 0 < (1 + P.referenceLog kb w.re) ^ G.bufferPower := pow_pos (by linarith) _
    have hnum : 0 < P.scale kb w.re := Real.exp_pos _
    have hre : 0 < ((G.determination sign j).scale kb w).re :=
      (div_pos hnum hden).trans_le (G.retained_buffer sign j kb w hjk hw)
    change 0 < (Complex.exp ((G.determination sign j).logarithm kb w)).re at hre
    rw [Complex.exp_re] at hre
    by_contra hcos
    have hnonpos : Real.exp ((G.determination sign j).logarithm kb w).re *
        Real.cos ((G.determination sign j).logarithm kb w).im ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (Real.exp_pos ((G.determination sign j).logarithm kb w).re).le (le_of_not_gt hcos)
    linarith
  let f : ℝ → ℝ := fun t => ((G.determination sign j).logarithm kb (atHeight sign u t)).im
  have hanchor : ∃ t₀ : ℝ,
      atHeight sign u t₀ ∈ (G.room sign j).domain ∧
        f t₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    by_cases hj0 : j.val = 0
    · have hroot := G.root_ray j hj0 sign u hroomstart
      have hline0 : atHeight sign u 0 = (u : ℂ) := by
        apply Complex.ext <;> simp [atHeight]
      have hroom0 : atHeight sign u 0 ∈ (G.room sign j).domain := by
        rw [hline0]
        exact hroot
      have hangle0 := G.angular_imaginary sign j kb (u : ℂ) hjk hroot
      have hphase0 : |f 0| ≤ 0 := by simpa [f, hline0] using hangle0
      have hf0 : f 0 = 0 := abs_eq_zero.mp (le_antisymm hphase0 (abs_nonneg _))
      have hbound0 : |f 0| < 3 * Real.pi / 2 := by
        rw [hf0]
        nlinarith [Real.pi_pos]
      exact ⟨0, hroom0, positive_cos_phase_bound_local (hcosRoom _ hroom0) hbound0⟩
    · have hjpos : 0 < j.val := by omega
      let prev : Fin m := ⟨j.val - 1, by omega⟩
      let gp := (G.room sign prev).good u
      have hstartp : (G.room sign prev).start < u := by
        rw [G.common_start sign prev]
        exact hcommon
      have hsmallp := (G.room sign prev).collar_small u hstartp
      have hcollarp := (G.room sign prev).collar_positive u hstartp
      have hwidthp := (G.room sign prev).side_positive u hstartp
      have horderp := (G.room sign prev).ordered u hstartp
      have hgoodLower : (G.room sign prev).lower u < gp :=
        horderp.1.trans (sub_lt_self _ hcollarp)
      have hgoodUpper : gp < (G.room sign prev).upper u := by
        have h₁ : gp < gp + (G.room sign prev).collarWidth u := by linarith
        have h₂ := horderp.2.1
        have h₃ : (G.room sign prev).side u - (G.room sign prev).sideWidth u <
            (G.room sign prev).side u + (G.room sign prev).sideWidth u := by linarith
        exact h₁.trans (h₂.trans (h₃.trans horderp.2.2))
      have hwgood : atHeight sign u gp ∈ (G.room sign prev).domain :=
        (atHeight_mem_band_iff_cov (G.room sign prev) u gp).2 ⟨hstartp, hgoodLower, hgoodUpper⟩
      let wgood := atHeight sign u gp
      let θp := ((G.determination sign prev).logarithm prev wgood).im
      have hgoodphase := G.good_phase sign prev u hstartp
      have hθpabs : |θp| < Real.pi / 2 := by
        cases sign with
        | false =>
            have hneg : θp < 0 := by simpa [θp, wgood, gp, lateralSign] using hgoodphase.1
            rw [abs_of_neg hneg]
            simpa [θp, wgood, gp, lateralSign] using hgoodphase.2
        | true =>
            have hpos : 0 < θp := by simpa [θp, wgood, gp, lateralSign] using hgoodphase.1
            rw [abs_of_pos hpos]
            simpa [θp, wgood, gp, lateralSign] using hgoodphase.2
      have hratepPos : 0 < P.rate prev u := G.rates_positive sign prev u hstartp
      have hanglep := G.angular_imaginary sign prev prev wgood le_rfl hwgood
      have himp : wgood.im = lateralSign sign * gp := by simp [wgood, atHeight]
      have hlateralAbs : |lateralSign sign| = 1 := by cases sign <;> simp [lateralSign]
      have himpAbs : |wgood.im| = gp := by
        rw [himp, abs_mul, hlateralAbs, one_mul, abs_of_pos hsmallp.1]
      have hanglep' : |θp - wgood.im * P.rate prev u| ≤
          G.error.value u * |wgood.im| * P.rate prev u := by
        simpa [θp, wgood, atHeight, u] using hanglep
      have hanglepBound : |θp - wgood.im * P.rate prev u| ≤
          (1 / 4 : ℝ) * (gp * P.rate prev u) := by
        calc
          |θp - wgood.im * P.rate prev u| ≤
              G.error.value u * |wgood.im| * P.rate prev u := hanglep'
          _ = G.error.value u * (gp * P.rate prev u) := by rw [himpAbs]; ring
          _ ≤ (1 / 4 : ℝ) * (gp * P.rate prev u) :=
            mul_le_mul_of_nonneg_right herror (mul_nonneg hsmallp.1.le hratepPos.le)
      have hprodAbs : |wgood.im * P.rate prev u| = gp * P.rate prev u := by
        rw [abs_mul, himpAbs, abs_of_pos hratepPos]
      have htrianglep : gp * P.rate prev u ≤ |θp| + |wgood.im * P.rate prev u - θp| := by
        calc
          gp * P.rate prev u = |wgood.im * P.rate prev u| := hprodAbs.symm
          _ = |(wgood.im * P.rate prev u - θp) + θp| := by congr 1; ring
          _ ≤ |θp| + |wgood.im * P.rate prev u - θp| := by
            simpa [add_comm] using abs_add_le (wgood.im * P.rate prev u - θp) θp
      have hdiffp : |wgood.im * P.rate prev u - θp| ≤ (1 / 4 : ℝ) * (gp * P.rate prev u) := by
        simpa [abs_sub_comm] using hanglepBound
      have hgoodRate : gp * P.rate prev u < 2 * Real.pi / 3 := by
        linarith [htrianglep, hdiffp, hθpabs]
      have henter : (G.room sign j).lower u =
          (G.room sign prev).good u - (G.room sign prev).collarWidth u := by
        simpa [prev] using G.entering_boundary sign j hjpos u hcommon
      have hlowerGood : (G.room sign j).lower u < gp := by
        rw [henter]
        exact sub_lt_self _ hcollarp
      have horderj := (G.room sign j).ordered u hroomstart
      have hcollarj := (G.room sign j).collar_positive u hroomstart
      have hwidthj := (G.room sign j).side_positive u hroomstart
      have hlowerUpper : (G.room sign j).lower u < (G.room sign j).upper u := by
        rcases horderj with ⟨ho₁, ho₂, ho₃⟩
        linarith
      have hloMin : (G.room sign j).lower u < min ((G.room sign j).upper u) gp :=
        lt_min hlowerUpper hlowerGood
      let t₀ := ((G.room sign j).lower u + min ((G.room sign j).upper u) gp) / 2
      have ht₀Lower : (G.room sign j).lower u < t₀ := by dsimp [t₀]; linarith
      have hlowerPos : 0 < (G.room sign j).lower u := by
        rw [henter]
        linarith [hsmallp.1, hsmallp.2]
      have ht₀Pos : 0 < t₀ := lt_trans hlowerPos ht₀Lower
      have ht₀Upper : t₀ < (G.room sign j).upper u := by
        dsimp [t₀]
        linarith [min_le_left ((G.room sign j).upper u) gp]
      have ht₀Good : t₀ < gp := by
        dsimp [t₀]
        linarith [min_le_right ((G.room sign j).upper u) gp]
      have hw₀ : atHeight sign u t₀ ∈ (G.room sign j).domain :=
        (atHeight_mem_band_iff_cov (G.room sign j) u t₀).2 ⟨hroomstart, ht₀Lower, ht₀Upper⟩
      let w₀ := atHeight sign u t₀
      let θ₀ := ((G.determination sign j).logarithm kb w₀).im
      have him₀ : w₀.im = lateralSign sign * t₀ := by simp [w₀, atHeight]
      have him₀Abs : |w₀.im| = t₀ := by
        rw [him₀, abs_mul, hlateralAbs, one_mul, abs_of_pos ht₀Pos]
      have hpj : prev < j := by
        dsimp [prev]
        change j.val - 1 < j.val
        omega
      have hpkb : prev < kb := lt_of_lt_of_le hpj hjk
      have hrateOrder : P.rate kb u < P.rate prev u :=
        G.real_rate_order sign j prev kb u hroomstart hpkb
      have ht₀Rate : t₀ * P.rate kb u ≤ gp * P.rate prev u := by
        calc
          t₀ * P.rate kb u ≤ gp * P.rate kb u :=
            mul_le_mul_of_nonneg_right ht₀Good.le hratePos.le
          _ ≤ gp * P.rate prev u :=
            mul_le_mul_of_nonneg_left hrateOrder.le hsmallp.1.le
      have hangle0 := G.angular_imaginary sign j kb w₀ hjk hw₀
      have hangle0' : |θ₀ - w₀.im * P.rate kb u| ≤
          G.error.value u * |w₀.im| * P.rate kb u := by
        simpa [θ₀, w₀, atHeight, u] using hangle0
      have hangle0Bound : |θ₀ - w₀.im * P.rate kb u| ≤
          (1 / 4 : ℝ) * (t₀ * P.rate kb u) := by
        calc
          |θ₀ - w₀.im * P.rate kb u| ≤
              G.error.value u * |w₀.im| * P.rate kb u := hangle0'
          _ = G.error.value u * (t₀ * P.rate kb u) := by rw [him₀Abs]; ring
          _ ≤ (1 / 4 : ℝ) * (t₀ * P.rate kb u) :=
            mul_le_mul_of_nonneg_right herror (mul_nonneg ht₀Pos.le hratePos.le)
      have hprod0Abs : |w₀.im * P.rate kb u| = t₀ * P.rate kb u := by
        rw [abs_mul, him₀Abs, abs_of_pos hratePos]
      have htriangle0 : |θ₀| ≤ |θ₀ - w₀.im * P.rate kb u| + |w₀.im * P.rate kb u| := by
        simpa [sub_add_cancel] using abs_add_le (θ₀ - w₀.im * P.rate kb u) (w₀.im * P.rate kb u)
      have hbound0 : |f t₀| < 3 * Real.pi / 2 := by
        have hθ₀ : f t₀ = θ₀ := rfl
        rw [hθ₀]
        linarith [htriangle0, hangle0Bound, hprod0Abs, ht₀Rate, hgoodRate]
      exact ⟨t₀, hw₀, positive_cos_phase_bound_local (hcosRoom _ hw₀) hbound0⟩
  obtain ⟨t₀, hroom₀, hphase₀⟩ := hanchor
  have hanchorBounds := (atHeight_mem_band_iff_cov (G.room sign j) u t₀).1 hroom₀
  let v := signedHeight sign z
  have hzline : atHeight sign u v = z := atHeight_signedHeight_cov sign z
  have hzroomline : atHeight sign u v ∈ (G.room sign j).domain := by
    rw [hzline]
    exact hz
  have hzBounds := (atHeight_mem_band_iff_cov (G.room sign j) u v).1 hzroomline
  have hpoints : ∀ s ∈ Set.Icc (min t₀ v) (max t₀ v),
      atHeight sign u s ∈ (G.room sign j).domain := by
    intro s hs
    exact (atHeight_mem_band_iff_cov (G.room sign j) u s).2
      ⟨hroomstart, (lt_min hanchorBounds.2.1 hzBounds.2.1).trans_le hs.1,
        hs.2.trans_lt (max_lt hanchorBounds.2.2 hzBounds.2.2)⟩
  have hlogContinuous : ContinuousOn
      (fun w : ℂ => ((G.determination sign j).logarithm kb w).im)
      ((G.determination sign j).domain) :=
    Complex.continuous_im.continuousOn.comp
      ((G.determination sign j).logarithm_smooth kb).continuousOn
      (fun _ _ => Set.mem_univ _)
  have hlineContinuous : Continuous (fun s : ℝ => atHeight sign u s) := by
    unfold atHeight
    fun_prop
  have hphaseContinuous : ContinuousOn f (Set.Icc (min t₀ v) (max t₀ v)) :=
    hlogContinuous.comp hlineContinuous.continuousOn
      (fun s hs => G.domain_inside sign j (hpoints s hs))
  have hcosSlice : ∀ s ∈ Set.Icc (min t₀ v) (max t₀ v), 0 < Real.cos (f s) :=
    fun s hs => hcosRoom _ (hpoints s hs)
  have hphaseTarget := positive_cos_phase_propagates_local hphaseContinuous hcosSlice hphase₀
  change ((G.determination sign j).logarithm kb (atHeight sign u v)).im ∈ _ at hphaseTarget
  rwa [hzline] at hphaseTarget

private lemma not_straight_phase_and_angle {f_i f_n W_clk L_clk : ℂ}
    {A₁ A₀ v Λ_n Λ_i : ℝ} (hA₁ : 0 < A₁) (hA₀ : 0 < A₀)
    (hW_approx : ‖W_clk - (A₁ : ℂ) * Complex.exp f_i‖ ≤
      (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f_i‖)
    (hL_approx : ‖L_clk - (A₀ : ℂ) * Complex.exp f_n‖ ≤
      (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp f_n‖)
    (hnot_straight : (2 + 1 : ℝ) * L_clk.re ≤ ‖L_clk‖)
    (hθi : f_i.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hθn : f_n.im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hΛn_pos : 0 < Λ_n) (hΛ_lt : Λ_n < Λ_i)
    (hang_n : |f_n.im - v * Λ_n| ≤ (1 / 4 : ℝ) * |v| * Λ_n)
    (hang_i : |f_i.im - v * Λ_i| ≤ (1 / 4 : ℝ) * |v| * Λ_i) :
    4 * Real.pi / 15 < |v| * Λ_n ∧
      -1 * (‖L_clk‖ + ‖W_clk‖) < (W_clk * (starRingEnd ℂ) L_clk).re := by
  let W₀ : ℂ := (A₁ : ℂ) * Complex.exp f_i
  let L₀ : ℂ := (A₀ : ℂ) * Complex.exp f_n
  let δ₁ : ℂ := W_clk - W₀
  let δ₀ : ℂ := L_clk - L₀
  have hW₀_norm : ‖W₀‖ = A₁ * Real.exp f_i.re := by
    simp [W₀, Complex.norm_real, Real.norm_of_nonneg hA₁.le, Complex.norm_exp]
  have hL₀_norm : ‖L₀‖ = A₀ * Real.exp f_n.re := by
    simp [L₀, Complex.norm_real, Real.norm_of_nonneg hA₀.le, Complex.norm_exp]
  have hW₀_pos : 0 < ‖W₀‖ := by rw [hW₀_norm]; positivity
  have hL₀_pos : 0 < ‖L₀‖ := by rw [hL₀_norm]; positivity
  have hL₀_re : L₀.re = ‖L₀‖ * Real.cos f_n.im := by
    rw [hL₀_norm]
    simp [L₀, Complex.mul_re, Complex.exp_re]
    ring
  have hL_eq : L_clk = L₀ + δ₀ := by simp [δ₀]
  have hW_eq : W_clk = W₀ + δ₁ := by simp [δ₁]
  have hδ₀_norm : ‖δ₀‖ ≤ (1 / 32 : ℝ) * ‖L₀‖ := hL_approx
  have hδ₁_norm : ‖δ₁‖ ≤ (1 / 32 : ℝ) * ‖W₀‖ := hW_approx
  have hL_upper : ‖L_clk‖ ≤ (33 / 32 : ℝ) * ‖L₀‖ := by
    rw [hL_eq]
    linarith [norm_add_le L₀ δ₀, hδ₀_norm]
  have hL_re_lower : ‖L₀‖ * Real.cos f_n.im - (1 / 32 : ℝ) * ‖L₀‖ ≤ L_clk.re := by
    have hδ₀_re : -‖δ₀‖ ≤ δ₀.re := neg_le_of_abs_le (Complex.abs_re_le_norm δ₀)
    have hre_add : L_clk.re = L₀.re + δ₀.re := by rw [hL_eq, Complex.add_re]
    linarith [hL₀_re, hδ₀_re, hδ₀_norm]
  have hcos_n : Real.cos f_n.im ≤ 3 / 8 :=
    le_of_mul_le_mul_left (by linarith [hnot_straight, hL_upper, hL_re_lower]) hL₀_pos
  have hθn_gt : Real.pi / 3 < |f_n.im| := by
    by_contra hle
    push Not at hle
    have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |f_n.im| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
        (by linarith [Real.pi_pos]) hle
    rw [Real.cos_pi_div_three, Real.cos_abs] at hcos_ge
    linarith
  have hvΛ_abs : |v * Λ_n| = |v| * Λ_n := by rw [abs_mul, abs_of_pos hΛn_pos]
  have hθn_upper : |f_n.im| ≤ (5 / 4 : ℝ) * (|v| * Λ_n) := by
    have htri : |f_n.im| ≤ |f_n.im - v * Λ_n| + |v * Λ_n| := by
      simpa [sub_add_cancel] using abs_add_le (f_n.im - v * Λ_n) (v * Λ_n)
    linarith [htri, hang_n, hvΛ_abs]
  have hvΛ_lower : 4 * Real.pi / 15 < |v| * Λ_n := by linarith
  have hv_abs_pos : 0 < |v| := by
    by_contra h
    push Not at h
    have hv0 : |v| = 0 := le_antisymm h (abs_nonneg v)
    rw [hv0, zero_mul] at hvΛ_lower
    linarith [Real.pi_pos]
  have hv_ne : v ≠ 0 := abs_pos.mp hv_abs_pos
  have hdiff_le : |f_i.im - f_n.im| ≤ Real.pi / 3 := by
    apply abs_le.mpr
    rcases lt_or_gt_of_ne hv_ne with hv | hv
    · have hvabs : |v| = -v := abs_of_neg hv
      have hn_neg : f_n.im ≤ (3 / 4 : ℝ) * (v * Λ_n) := by
        have h2 := (abs_le.mp hang_n).2
        rw [hvabs] at h2
        linarith
      have hn_lt0 : f_n.im < 0 := by linarith [mul_neg_of_neg_of_pos hv hΛn_pos]
      have hn_lt_third : f_n.im < -(Real.pi / 3) := by
        have habs_n : |f_n.im| = -f_n.im := abs_of_neg hn_lt0
        linarith [hθn_gt]
      have hi_neg : f_i.im ≤ (3 / 4 : ℝ) * (v * Λ_i) := by
        have h2 := (abs_le.mp hang_i).2
        rw [hvabs] at h2
        linarith
      have h_order : v * Λ_i < v * Λ_n := mul_lt_mul_of_neg_left hΛ_lt hv
      have hvΛn_neg : v * Λ_n < -(4 * Real.pi / 15) := by
        rw [hvabs] at hvΛ_lower
        linarith
      have hi_lt_fifth : f_i.im < -(Real.pi / 5) := by
        linarith
      exact ⟨by linarith [hθi.1, hn_lt_third, Real.pi_pos],
        by linarith [hθn.1, hi_lt_fifth, Real.pi_pos]⟩
    · have hvabs : |v| = v := abs_of_pos hv
      have hn_pos : (3 / 4 : ℝ) * (v * Λ_n) ≤ f_n.im := by
        have h1 := (abs_le.mp hang_n).1
        rw [hvabs] at h1
        linarith
      have hn_gt0 : 0 < f_n.im := by linarith [mul_pos hv hΛn_pos]
      have hn_gt_third : Real.pi / 3 < f_n.im := by
        have habs_n : |f_n.im| = f_n.im := abs_of_pos hn_gt0
        linarith [hθn_gt]
      have hi_pos : (3 / 4 : ℝ) * (v * Λ_i) ≤ f_i.im := by
        have h1 := (abs_le.mp hang_i).1
        rw [hvabs] at h1
        linarith
      have h_order : v * Λ_n < v * Λ_i := mul_lt_mul_of_pos_left hΛ_lt hv
      have hvΛn_pos : 4 * Real.pi / 15 < v * Λ_n := by
        rwa [hvabs] at hvΛ_lower
      have hi_gt_fifth : Real.pi / 5 < f_i.im := by
        linarith
      exact ⟨by linarith [hθn.2, hi_gt_fifth, Real.pi_pos],
        by linarith [hθi.2, hn_gt_third, Real.pi_pos]⟩
  have hcos_diff : 1 / 2 ≤ Real.cos (f_i.im - f_n.im) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
      (by linarith [Real.pi_pos]) hdiff_le
  have hprod₀_re : (W₀ * (starRingEnd ℂ) L₀).re =
      ‖W₀‖ * ‖L₀‖ * Real.cos (f_i.im - f_n.im) := by
    rw [hW₀_norm, hL₀_norm, Real.cos_sub]
    simp [W₀, L₀, map_mul, Complex.conj_ofReal, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, Complex.exp_re, Complex.exp_im]
    ring
  let Eprod : ℂ := W_clk * (starRingEnd ℂ) L_clk - W₀ * (starRingEnd ℂ) L₀
  have hEprod_eq : Eprod =
      W₀ * (starRingEnd ℂ) δ₀ + δ₁ * (starRingEnd ℂ) L₀ + δ₁ * (starRingEnd ℂ) δ₀ := by
    dsimp [Eprod]
    rw [hW_eq, hL_eq, map_add]
    ring
  have hEprod_norm : ‖Eprod‖ ≤ (65 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
    have ht1 : ‖W₀‖ * ‖δ₀‖ ≤ (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
      calc
        ‖W₀‖ * ‖δ₀‖ ≤ ‖W₀‖ * ((1 / 32 : ℝ) * ‖L₀‖) :=
          mul_le_mul_of_nonneg_left hδ₀_norm hW₀_pos.le
        _ = (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
    have ht2 : ‖δ₁‖ * ‖L₀‖ ≤ (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
      calc
        ‖δ₁‖ * ‖L₀‖ ≤ ((1 / 32 : ℝ) * ‖W₀‖) * ‖L₀‖ :=
          mul_le_mul_of_nonneg_right hδ₁_norm hL₀_pos.le
        _ = (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
    have ht3 : ‖δ₁‖ * ‖δ₀‖ ≤ (1 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by
      calc
        ‖δ₁‖ * ‖δ₀‖ ≤ ((1 / 32 : ℝ) * ‖W₀‖) * ((1 / 32 : ℝ) * ‖L₀‖) :=
          mul_le_mul hδ₁_norm hδ₀_norm (norm_nonneg _) (mul_nonneg (by positivity) hW₀_pos.le)
        _ = (1 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
    calc
      ‖Eprod‖ = ‖W₀ * (starRingEnd ℂ) δ₀ + δ₁ * (starRingEnd ℂ) L₀ + δ₁ * (starRingEnd ℂ) δ₀‖ := by
        rw [hEprod_eq]
      _ ≤ ‖W₀ * (starRingEnd ℂ) δ₀ + δ₁ * (starRingEnd ℂ) L₀‖ + ‖δ₁ * (starRingEnd ℂ) δ₀‖ :=
        norm_add_le _ _
      _ ≤ ‖W₀ * (starRingEnd ℂ) δ₀‖ + ‖δ₁ * (starRingEnd ℂ) L₀‖ + ‖δ₁ * (starRingEnd ℂ) δ₀‖ :=
        add_le_add (norm_add_le _ _) le_rfl
      _ = ‖W₀‖ * ‖δ₀‖ + ‖δ₁‖ * ‖L₀‖ + ‖δ₁‖ * ‖δ₀‖ := by
        have h1a : ‖W₀ * (starRingEnd ℂ) δ₀‖ = ‖W₀‖ * ‖δ₀‖ := by rw [norm_mul, RCLike.norm_conj]
        have h1b : ‖δ₁ * (starRingEnd ℂ) L₀‖ = ‖δ₁‖ * ‖L₀‖ := by rw [norm_mul, RCLike.norm_conj]
        have h1c : ‖δ₁ * (starRingEnd ℂ) δ₀‖ = ‖δ₁‖ * ‖δ₀‖ := by rw [norm_mul, RCLike.norm_conj]
        rw [h1a, h1b, h1c]
      _ ≤ (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) + (1 / 32 : ℝ) * (‖W₀‖ * ‖L₀‖) +
          (1 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) :=
        add_le_add (add_le_add ht1 ht2) ht3
      _ = (65 / 1024 : ℝ) * (‖W₀‖ * ‖L₀‖) := by ring
  have hEprod_re : -‖Eprod‖ ≤ Eprod.re := neg_le_of_abs_le (Complex.abs_re_le_norm Eprod)
  have hprod_re_pos : 0 < (W_clk * (starRingEnd ℂ) L_clk).re := by
    have hsplit : (W_clk * (starRingEnd ℂ) L_clk).re = (W₀ * (starRingEnd ℂ) L₀).re + Eprod.re := by
      dsimp [Eprod]
      ring
    have hWL_pos : 0 < ‖W₀‖ * ‖L₀‖ := mul_pos hW₀_pos hL₀_pos
    have hmain_prod : (1 / 2 : ℝ) * (‖W₀‖ * ‖L₀‖) ≤ (W₀ * (starRingEnd ℂ) L₀).re := by
      rw [hprod₀_re]
      calc
        (1 / 2 : ℝ) * (‖W₀‖ * ‖L₀‖) = (‖W₀‖ * ‖L₀‖) * (1 / 2 : ℝ) := by ring
        _ ≤ (‖W₀‖ * ‖L₀‖) * Real.cos (f_i.im - f_n.im) :=
          mul_le_mul_of_nonneg_left hcos_diff hWL_pos.le
    linarith only [hsplit, hmain_prod, hEprod_re, hEprod_norm, hWL_pos]
  refine ⟨hvΛ_lower, ?_⟩
  have hnonpos : -1 * (‖L_clk‖ + ‖W_clk‖) ≤ 0 := by
    linarith only [norm_nonneg L_clk, norm_nonneg W_clk]
  linarith only [hnonpos, hprod_re_pos]

private lemma damping_clause_of_bounds {f_i f_n W_clk L_clk : ℂ}
    {A₁ A₀ K₁ M' ℓ_i ℓ_n Λ_i Λ_n v : ℝ} {p : ℕ}
    (hA₁ : 0 < A₁) (hA₀ : 0 < A₀) (hM'1 : 1 ≤ M')
    (href_i : 1 < ℓ_i) (href_n : 1 < ℓ_n)
    (hW_approx : ‖W_clk - (A₁ : ℂ) * Complex.exp f_i‖ ≤
      (1 / 32 : ℝ) * ‖(A₁ : ℂ) * Complex.exp f_i‖)
    (hL_approx : ‖L_clk - (A₀ : ℂ) * Complex.exp f_n‖ ≤
      (1 / 32 : ℝ) * ‖(A₀ : ℂ) * Complex.exp f_n‖)
    (hvΛ_lower : 4 * Real.pi / 15 < |v| * Λ_n)
    (hvΛi_le : |v| * Λ_i ≤ M')
    (hℓi_le_rate : ℓ_i ≤ M' * Λ_i)
    (hΛn_le_poly : Λ_n ≤ M' * ℓ_n ^ (p + 1))
    (hre_i_upper : f_i.re ≤ ℓ_i + 1)
    (hre_n_lower : ℓ_n - 1 ≤ f_n.re)
    (hre_n_upper : f_n.re ≤ ℓ_n + 1)
    (hW_re_pos : 0 < W_clk.re)
    (hA₁_exp_le : A₁ * Real.exp ℓ_i ≤ 4 * (1 + ℓ_i) ^ p * W_clk.re)
    (hxn_two : 1 + Real.log (max 1 (2 / A₀)) ≤ ℓ_n)
    (hxn_log : Real.log (2 * A₀) + 2 ≤ ℓ_n)
    (hdamp_exp_raw : ((16 * Real.exp 1 * max K₁ 1 *
        (1 + 15 * M' ^ 3 / (4 * Real.pi)) ^ p) / (A₀ / (2 * Real.exp 1))) *
          ℓ_n ^ ((p + 1) * p + 1) ≤ Real.exp ℓ_n) :
    K₁ * (Real.log ‖L_clk‖ + 1) * ‖W_clk‖ <
      ‖L_clk‖ * W_clk.re + 1 * (‖L_clk‖ + ‖W_clk‖) := by
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos hM'1
  let K₁' : ℝ := max K₁ 1
  have hK₁'_pos : 0 < K₁' := lt_of_lt_of_le one_pos (le_max_right K₁ 1)
  let C_poly : ℝ := 1 + 15 * M' ^ 3 / (4 * Real.pi)
  have hC_poly_pos : 0 < C_poly := by
    dsimp [C_poly]
    have := Real.pi_pos
    positivity
  -- Step 1: (1 + ℓ_i)^p ≤ C_poly^p * ℓ_n^((p+1)*p)
  have hv_pos : 0 < |v| := by
    by_contra h
    push Not at h
    have hv0 : |v| = 0 := le_antisymm h (abs_nonneg _)
    rw [hv0, zero_mul] at hvΛ_lower
    linarith [Real.pi_pos]
  have hΛi_le_n : Λ_i ≤ (15 * M' / (4 * Real.pi)) * Λ_n := by
    have hpi_pos : 0 < 4 * Real.pi / 15 := by linarith [Real.pi_pos]
    have hmul : (|v| * Λ_i) * (4 * Real.pi / 15) ≤ M' * (|v| * Λ_n) :=
      mul_le_mul hvΛi_le hvΛ_lower.le hpi_pos.le hM'_pos.le
    have hrew : M' * (|v| * Λ_n) =
        ((15 * M' / (4 * Real.pi)) * Λ_n) * (|v| * (4 * Real.pi / 15)) := by
      have := Real.pi_pos.ne'
      field_simp
    have hrewL : (|v| * Λ_i) * (4 * Real.pi / 15) = Λ_i * (|v| * (4 * Real.pi / 15)) := by
      ring
    rw [hrewL, hrew] at hmul
    exact le_of_mul_le_mul_right hmul (mul_pos hv_pos hpi_pos)
  have h1_ℓi_le : 1 + ℓ_i ≤ C_poly * ℓ_n ^ (p + 1) := by
    have h1_le_pow : 1 ≤ ℓ_n ^ (p + 1) := one_le_pow₀ href_n.le
    have hcoeff_nn : 0 ≤ 15 * M' / (4 * Real.pi) := by
      have := Real.pi_pos
      positivity
    have hℓi_bound : ℓ_i ≤ (15 * M' ^ 3 / (4 * Real.pi)) * ℓ_n ^ (p + 1) := by
      calc
        ℓ_i ≤ M' * Λ_i := hℓi_le_rate
        _ ≤ M' * ((15 * M' / (4 * Real.pi)) * Λ_n) :=
          mul_le_mul_of_nonneg_left hΛi_le_n hM'_pos.le
        _ ≤ M' * ((15 * M' / (4 * Real.pi)) * (M' * ℓ_n ^ (p + 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hΛn_le_poly hcoeff_nn) hM'_pos.le
        _ = (15 * M' ^ 3 / (4 * Real.pi)) * ℓ_n ^ (p + 1) := by ring
    have hsum : 1 + ℓ_i ≤ 1 * ℓ_n ^ (p + 1) + (15 * M' ^ 3 / (4 * Real.pi)) * ℓ_n ^ (p + 1) := by
      linarith
    have hcomb : 1 * ℓ_n ^ (p + 1) + (15 * M' ^ 3 / (4 * Real.pi)) * ℓ_n ^ (p + 1) =
        C_poly * ℓ_n ^ (p + 1) := by
      dsimp [C_poly]
      ring
    linarith
  have h1_ℓi_pow : (1 + ℓ_i) ^ p ≤ C_poly ^ p * ℓ_n ^ ((p + 1) * p) := by
    calc
      (1 + ℓ_i) ^ p ≤ (C_poly * ℓ_n ^ (p + 1)) ^ p :=
        pow_le_pow_left₀ (by linarith [href_i]) h1_ℓi_le p
      _ = C_poly ^ p * ℓ_n ^ ((p + 1) * p) := by rw [mul_pow, ← pow_mul]
  -- Step 2: Bound ‖W_clk‖
  let W₀ : ℂ := (A₁ : ℂ) * Complex.exp f_i
  have hW₀_norm : ‖W₀‖ = A₁ * Real.exp f_i.re := by
    simp [W₀, Complex.norm_real, Real.norm_of_nonneg hA₁.le, Complex.norm_exp]
  have hW_le_W₀ : ‖W_clk‖ ≤ 2 * ‖W₀‖ := by
    have htri : ‖W_clk‖ ≤ ‖W₀‖ + ‖W_clk - W₀‖ := by
      simpa [add_sub_cancel] using norm_add_le W₀ (W_clk - W₀)
    linarith [hW_approx, norm_nonneg W₀]
  have hW₀_le_exp : ‖W₀‖ ≤ Real.exp 1 * (A₁ * Real.exp ℓ_i) := by
    have hexp : Real.exp f_i.re ≤ Real.exp 1 * Real.exp ℓ_i := by
      rw [← Real.exp_add, add_comm]
      exact Real.exp_le_exp.mpr hre_i_upper
    calc
      ‖W₀‖ = A₁ * Real.exp f_i.re := hW₀_norm
      _ ≤ A₁ * (Real.exp 1 * Real.exp ℓ_i) := mul_le_mul_of_nonneg_left hexp hA₁.le
      _ = Real.exp 1 * (A₁ * Real.exp ℓ_i) := by ring
  have hW_norm_upper : ‖W_clk‖ ≤ 8 * Real.exp 1 * C_poly ^ p * ℓ_n ^ ((p + 1) * p) * W_clk.re := by
    calc
      ‖W_clk‖ ≤ 2 * (Real.exp 1 * (A₁ * Real.exp ℓ_i)) := by linarith
      _ = 2 * Real.exp 1 * (A₁ * Real.exp ℓ_i) := by ring
      _ ≤ 2 * Real.exp 1 * (4 * (1 + ℓ_i) ^ p * W_clk.re) :=
        mul_le_mul_of_nonneg_left hA₁_exp_le (by positivity)
      _ = 8 * Real.exp 1 * W_clk.re * (1 + ℓ_i) ^ p := by ring
      _ ≤ 8 * Real.exp 1 * W_clk.re * (C_poly ^ p * ℓ_n ^ ((p + 1) * p)) :=
        mul_le_mul_of_nonneg_left h1_ℓi_pow (by positivity)
      _ = 8 * Real.exp 1 * C_poly ^ p * ℓ_n ^ ((p + 1) * p) * W_clk.re := by ring
  -- Step 3: Bounds on ‖L_clk‖ and Real.log ‖L_clk‖ + 1
  let L₀ : ℂ := (A₀ : ℂ) * Complex.exp f_n
  have hL₀_norm : ‖L₀‖ = A₀ * Real.exp f_n.re := by
    simp [L₀, Complex.norm_real, Real.norm_of_nonneg hA₀.le, Complex.norm_exp]
  have hL_lower_L₀ : (31 / 32 : ℝ) * ‖L₀‖ ≤ ‖L_clk‖ := by
    have htri : ‖L₀‖ ≤ ‖L_clk‖ + ‖L_clk - L₀‖ := by
      simpa [sub_sub_cancel] using norm_sub_le L_clk (L_clk - L₀)
    linarith [hL_approx]
  have hL_upper_L₀ : ‖L_clk‖ ≤ 2 * ‖L₀‖ := by
    have htri : ‖L_clk‖ ≤ ‖L₀‖ + ‖L_clk - L₀‖ := by
      simpa [add_sub_cancel] using norm_add_le L₀ (L_clk - L₀)
    linarith [hL_approx, norm_nonneg L₀]
  have hL_norm_lower : (A₀ / (2 * Real.exp 1)) * Real.exp ℓ_n ≤ ‖L_clk‖ := by
    have hexp : Real.exp ℓ_n / Real.exp 1 ≤ Real.exp f_n.re := by
      rw [← Real.exp_sub]
      exact Real.exp_le_exp.mpr hre_n_lower
    have h1 : A₀ / (2 * Real.exp 1) * Real.exp ℓ_n ≤ (1 / 2 : ℝ) * ‖L₀‖ := by
      rw [hL₀_norm]
      calc
        A₀ / (2 * Real.exp 1) * Real.exp ℓ_n =
            ((1 / 2 : ℝ) * A₀) * (Real.exp ℓ_n / Real.exp 1) := by ring
        _ ≤ ((1 / 2 : ℝ) * A₀) * Real.exp f_n.re :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (1 / 2 : ℝ) * (A₀ * Real.exp f_n.re) := by ring
    linarith [hL_lower_L₀, norm_nonneg L₀]
  have hL_ge_one : 1 ≤ ‖L_clk‖ := by
    have hmax_pos : 0 < max 1 (2 / A₀) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hexp : 2 / A₀ ≤ Real.exp f_n.re := by
      calc
        2 / A₀ ≤ max 1 (2 / A₀) := le_max_right _ _
        _ = Real.exp (Real.log (max 1 (2 / A₀))) := (Real.exp_log hmax_pos).symm
        _ ≤ Real.exp f_n.re := Real.exp_le_exp.mpr (by linarith [hxn_two, hre_n_lower])
    have hL₀_two : 2 ≤ ‖L₀‖ := by
      rw [hL₀_norm, mul_comm]
      exact (div_le_iff₀ hA₀).mp hexp
    linarith [hL_lower_L₀]
  have hlog_L_nonneg : 0 ≤ Real.log ‖L_clk‖ := Real.log_nonneg hL_ge_one
  have hlog_L_upper : Real.log ‖L_clk‖ + 1 ≤ 2 * ℓ_n := by
    have hL_exp : ‖L_clk‖ ≤ Real.exp (Real.log (2 * A₀) + (ℓ_n + 1)) := by
      rw [Real.exp_add, Real.exp_log (by positivity)]
      have hexp : Real.exp f_n.re ≤ Real.exp (ℓ_n + 1) := Real.exp_le_exp.mpr hre_n_upper
      have h2L₀ : 2 * ‖L₀‖ ≤ 2 * A₀ * Real.exp (ℓ_n + 1) := by
        rw [hL₀_norm]
        calc
          2 * (A₀ * Real.exp f_n.re) = (2 * A₀) * Real.exp f_n.re := by ring
          _ ≤ (2 * A₀) * Real.exp (ℓ_n + 1) := mul_le_mul_of_nonneg_left hexp (by positivity)
      linarith [hL_upper_L₀]
    have hlog_le : Real.log ‖L_clk‖ ≤ Real.log (2 * A₀) + (ℓ_n + 1) := by
      simpa [Real.log_exp] using Real.log_le_log (by linarith [hL_ge_one]) hL_exp
    linarith
  -- Step 4: Exponential beats polynomial
  have hdamp_exp :
      16 * Real.exp 1 * K₁' * C_poly ^ p * ℓ_n ^ ((p + 1) * p + 1) ≤ ‖L_clk‖ := by
    have hc_pos : 0 < A₀ / (2 * Real.exp 1) := by positivity
    have hmul : (A₀ / (2 * Real.exp 1)) *
        (((16 * Real.exp 1 * K₁' * C_poly ^ p) / (A₀ / (2 * Real.exp 1))) *
          ℓ_n ^ ((p + 1) * p + 1)) ≤
        (A₀ / (2 * Real.exp 1)) * Real.exp ℓ_n :=
      mul_le_mul_of_nonneg_left hdamp_exp_raw hc_pos.le
    have hrew : (A₀ / (2 * Real.exp 1)) *
        (((16 * Real.exp 1 * K₁' * C_poly ^ p) / (A₀ / (2 * Real.exp 1))) *
          ℓ_n ^ ((p + 1) * p + 1)) =
        16 * Real.exp 1 * K₁' * C_poly ^ p * ℓ_n ^ ((p + 1) * p + 1) := by
      have := hc_pos.ne'
      field_simp
    rw [hrew] at hmul
    exact hmul.trans hL_norm_lower
  have hmain_le : K₁ * (Real.log ‖L_clk‖ + 1) * ‖W_clk‖ ≤ ‖L_clk‖ * W_clk.re := by
    calc
      K₁ * (Real.log ‖L_clk‖ + 1) * ‖W_clk‖ ≤
          K₁' * (Real.log ‖L_clk‖ + 1) * ‖W_clk‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_right (le_max_left K₁ 1) (by linarith [hlog_L_nonneg])
      _ ≤ K₁' * (2 * ℓ_n) *
          (8 * Real.exp 1 * C_poly ^ p * ℓ_n ^ ((p + 1) * p) * W_clk.re) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hlog_L_upper hK₁'_pos.le)
          hW_norm_upper (norm_nonneg _)
          (mul_nonneg hK₁'_pos.le (by linarith [href_n]))
      _ = (16 * Real.exp 1 * K₁' * C_poly ^ p * (ℓ_n * ℓ_n ^ ((p + 1) * p))) * W_clk.re := by
        ring
      _ = (16 * Real.exp 1 * K₁' * C_poly ^ p * ℓ_n ^ ((p + 1) * p + 1)) * W_clk.re := by
        rw [pow_succ']
      _ ≤ ‖L_clk‖ * W_clk.re :=
        mul_le_mul_of_nonneg_right hdamp_exp hW_re_pos.le
  have hextra_pos : 0 < 1 * (‖L_clk‖ + ‖W_clk‖) := by
    linarith [hL_ge_one, norm_nonneg W_clk]
  linarith

/-- Up to the leading band, far room points of chart-room tests have straight clocks or satisfy the angle and damping conditions of
the polygon with offset constant `K₁`. Source: `08-mixed.tex:128–206,282–290`. -/
theorem fastCentral_cover_angles {A : PrimitiveFlagMap (.mixed S C) D} (g : MixedUnbalancedGeometry A 1)
    {Φ : MixedFastChartLibrary S} (κ : MixedFastConstants g Φ) (K₁ : ℝ) :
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
                          (∀ (u : ℝ), T.geometry.error.value u ≤ ε.value u) →
                            ∀ (sign : Bool) (j : Fin m) (z : ℂ),
                              j ≤ g.leadingNode 1 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                                  ‖((fastChartData A).point (T.input z)).1.1‖ <
                                      (2 + 1) * ((fastChartData A).point (T.input z)).1.1.re ∨
                                    (-1 * (‖((fastChartData A).point (T.input z)).1.1‖ +
                                          ‖((fastChartData A).point (T.input z)).1.2‖) <
                                        (((fastChartData A).point (T.input z)).1.2 *
                                          (starRingEnd ℂ) ((fastChartData A).point (T.input z)).1.1).re ∧
                                      K₁ * (Real.log ‖((fastChartData A).point (T.input z)).1.1‖ + 1) *
                                          ‖((fastChartData A).point (T.input z)).1.2‖ <
                                        ‖((fastChartData A).point (T.input z)).1.1‖ *
                                            ((fastChartData A).point (T.input z)).1.2.re +
                                          1 * (‖((fastChartData A).point (T.input z)).1.1‖ +
                                            ‖((fastChartData A).point (T.input z)).1.2‖)) := by
  intro W hw_extra M p ε
  let i : Fin m := g.leadingNode 1
  let n₀ : Fin m := g.leadingNode 0
  have hm : 0 < m := i.pos
  let last : Fin m := ⟨m - 1, by omega⟩
  have hi_lt_n : i < n₀ := by
    simpa [i, n₀, otherMixedClock] using g.dominant_earlier
  let c₀ : Space m := g.clockRow 0
  let c₁ : Space m := g.clockRow 1
  let A₀ : ℝ := c₀ n₀
  let A₁ : ℝ := c₁ i
  have hA₀_pos : 0 < A₀ := g.leading_pos 0
  have hA₁_pos : 0 < A₁ := g.leading_pos 1
  have hlow₀ : ∀ l, l < n₀ → c₀ l = 0 := g.leading_before 0
  have hlow₁ : ∀ l, l < i → c₁ l = 0 := g.leading_before 1
  obtain ⟨R₀, _, hR₀⟩ := exists_clock_box_bound κ
  let M' : ℝ := max M 1
  have hM'1 : 1 ≤ M' := le_max_right M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le one_pos hM'1
  have hvanishing : ∀ᶠ u : ℝ in atTop, ε.value u < (1 / 4 : ℝ) :=
    ε.tends_zero.eventually (isOpen_Iio.mem_nhds (by norm_num))
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1 hvanishing
  obtain ⟨H_dom, hH_dom_chart, hH_dom⟩ :=
    chart_primary_dominance (n := n) (k := k) (b := b) (C := D) c₁ i hA₁_pos hlow₁ M' p ε
  let g₀ : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₀ q|) / A₀))
  let g₁ : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁))
  let H_gap₀ : RateThreshold m := ⟨laterGapComparisons m n₀ g₀⟩
  let H_gap₁ : RateThreshold m := ⟨laterGapComparisons m i g₁⟩
  obtain ⟨x_buf, _, hx_buf⟩ := exp_div_one_add_pow_eventually_ge_local p (4 * R₀ / A₁)
  let x_i : ℝ := max (1 + Real.log (max 1 (64 * R₀ / A₁))) x_buf
  let C_poly : ℝ := 1 + 15 * M' ^ 3 / (4 * Real.pi)
  let q_exp : ℕ := (p + 1) * p + 1
  let C_damp : ℝ := (16 * Real.exp 1 * max K₁ 1 * C_poly ^ p) / (A₀ / (2 * Real.exp 1))
  obtain ⟨x_damp, _, hx_damp⟩ := exp_ge_mul_pow_eventually q_exp C_damp
  let x_n : ℝ := max
    (max (1 + Real.log (max 1 (64 * R₀ / A₀))) (1 + Real.log (max 1 (2 / A₀))))
    (max (Real.log (2 * A₀) + 2) x_damp)
  let H_logs : RateThreshold m :=
    ⟨[(RateExpression.logarithm last, Real.exp u₀),
      (RateExpression.logarithm i, x_i),
      (RateExpression.logarithm n₀, x_n)]⟩
  have hH_logs_chart : ∀ e ∈ H_logs.comparisons, ChartComparison e := by
    intro e he
    simp only [H_logs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨n₀, rfl⟩
  refine ⟨thresholdJoin H_dom (thresholdJoin H_gap₀ (thresholdJoin H_gap₁ H_logs)),
    thresholdJoin_comparisons hH_dom_chart
      (thresholdJoin_comparisons laterGapComparisons_chart
        (thresholdJoin_comparisons laterGapComparisons_chart hH_logs_chart)), ?_⟩
  intro T hbox hrooms hM hbuf hpoly herr sign j z hji hz hready
  simp only [ready_thresholdJoin] at hready
  rcases hready with ⟨hr_dom, hr_gap₀, hr_gap₁, hr_logs⟩
  let G := T.geometry
  let B := G.determination sign j
  let u := z.re
  have hjn : j ≤ n₀ := hji.trans hi_lt_n.le
  have hroomstart : (G.room sign j).start < u := hz.1
  have hcommon : G.commonStart < u := by
    rw [← G.common_start sign j]
    exact hroomstart
  have hpathstart : T.path.start < u := lt_of_le_of_lt G.path_start hcommon
  -- Unpack H_logs readiness
  have hready_last : Real.exp u₀ ≤ T.path.referenceLog last u := by
    have h := hr_logs (RateExpression.logarithm last, Real.exp u₀) (by simp [H_logs])
    exact h
  have hlast_eq : T.path.smallestNode = last := by
    apply Fin.ext
    have := T.path.smallest_last
    dsimp [last]
    omega
  rw [← hlast_eq, T.path.smallest_log u hpathstart] at hready_last
  have hu₀_le : u₀ ≤ u := Real.exp_le_exp.mp hready_last
  have herror_quarter : G.error.value u ≤ (1 / 4 : ℝ) :=
    (herr u).trans (hu₀ u hu₀_le).le
  have herror_one : G.error.value u ≤ 1 := herror_quarter.trans (by norm_num)
  have hready_i : x_i ≤ T.path.referenceLog i u :=
    hr_logs (RateExpression.logarithm i, x_i) (by simp [H_logs])
  have hready_n : x_n ≤ T.path.referenceLog n₀ u :=
    hr_logs (RateExpression.logarithm n₀, x_n) (by simp [H_logs])
  have hgap₀ := ready_laterGapComparisons hr_gap₀
  have hgap₁ := ready_laterGapComparisons hr_gap₁
  -- Identify L_clk and W_clk with sums over B.scale
  let L_clk : ℂ := ((fastChartData A).point (T.input z)).1.1
  let W_clk : ℂ := ((fastChartData A).point (T.input z)).1.2
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign j z hz
  have hscale_eq : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz hbg l
  let rem₀ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  have hL_clk_eq : L_clk = ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z + rem₀ := by
    dsimp [L_clk, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscale_eq l]
    rfl
  have hW_clk_eq : W_clk = ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z + rem₁ := by
    dsimp [W_clk, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscale_eq l]
    rfl
  have hw_box : T.ordinary.value z ∈ κ.box := hbox sign j z hz
  have hrem₀_norm : ‖rem₀‖ ≤ R₀ := hR₀ _ hw_box 0
  have hrem₁_norm : ‖rem₁‖ ≤ R₀ := hR₀ _ hw_box 1
  -- Norm approximations to the leading terms
  have hxi_norm : 1 + Real.log (max 1 (64 * R₀ / A₁)) ≤ T.path.referenceLog i u :=
    (le_max_left _ _).trans hready_i
  have hxn_norm : 1 + Real.log (max 1 (64 * R₀ / A₀)) ≤ T.path.referenceLog n₀ u :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans hready_n
  have hL_approx : ‖L_clk - (A₀ : ℂ) * B.scale n₀ z‖ ≤
      (1 / 32 : ℝ) * ‖(A₀ : ℂ) * B.scale n₀ z‖ := by
    rw [hL_clk_eq]
    exact clock_norm_approx G hjn hz herror_one hA₀_pos hlow₀ hrem₀_norm hxn_norm hgap₀
  have hW_approx : ‖W_clk - (A₁ : ℂ) * B.scale i z‖ ≤
      (1 / 32 : ℝ) * ‖(A₁ : ℂ) * B.scale i z‖ := by
    rw [hW_clk_eq]
    exact clock_norm_approx G hji hz herror_one hA₁_pos hlow₁ hrem₁_norm hxi_norm hgap₁
  -- Split on the straightness disjunct for L_clk
  by_cases hstraight : ‖L_clk‖ < (2 + 1) * L_clk.re
  · exact Or.inl hstraight
  · right
    have hnot_straight : (2 + 1 : ℝ) * L_clk.re ≤ ‖L_clk‖ := le_of_not_gt hstraight
    -- Principal phases and angular speed bounds at n₀ and i
    have hθi : (B.logarithm i z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      retained_phase_principal G hji hz herror_quarter
    have hθn : (B.logarithm n₀ z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      retained_phase_principal G hjn hz herror_quarter
    have href_i : 1 < T.path.referenceLog i u := G.reference_positive sign j i u hroomstart
    have href_n : 1 < T.path.referenceLog n₀ u := G.reference_positive sign j n₀ u hroomstart
    have hΛn_pos : 0 < T.path.rate n₀ u :=
      lt_of_lt_of_le (div_pos (by linarith) G.constant_positive)
        (G.real_rate_bounds sign j n₀ u hroomstart).1
    have hΛ_lt : T.path.rate n₀ u < T.path.rate i u :=
      G.real_rate_order sign j i n₀ u hroomstart hi_lt_n
    have hΛi_pos : 0 < T.path.rate i u := lt_trans hΛn_pos hΛ_lt
    have hang_n : |(B.logarithm n₀ z).im - z.im * T.path.rate n₀ u| ≤
        (1 / 4 : ℝ) * |z.im| * T.path.rate n₀ u := by
      have h := G.angular_imaginary sign j n₀ z hjn hz
      calc
        |(B.logarithm n₀ z).im - z.im * T.path.rate n₀ u| ≤
            G.error.value u * |z.im| * T.path.rate n₀ u := h
        _ = G.error.value u * (|z.im| * T.path.rate n₀ u) := by ring
        _ ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate n₀ u) :=
          mul_le_mul_of_nonneg_right herror_quarter (mul_nonneg (abs_nonneg _) hΛn_pos.le)
        _ = (1 / 4 : ℝ) * |z.im| * T.path.rate n₀ u := by ring
    have hang_i : |(B.logarithm i z).im - z.im * T.path.rate i u| ≤
        (1 / 4 : ℝ) * |z.im| * T.path.rate i u := by
      have h := G.angular_imaginary sign j i z hji hz
      calc
        |(B.logarithm i z).im - z.im * T.path.rate i u| ≤
            G.error.value u * |z.im| * T.path.rate i u := h
        _ = G.error.value u * (|z.im| * T.path.rate i u) := by ring
        _ ≤ (1 / 4 : ℝ) * (|z.im| * T.path.rate i u) :=
          mul_le_mul_of_nonneg_right herror_quarter (mul_nonneg (abs_nonneg _) hΛi_pos.le)
        _ = (1 / 4 : ℝ) * |z.im| * T.path.rate i u := by ring
    obtain ⟨hvΛ_lower, hangle_clause⟩ :=
      not_straight_phase_and_angle hA₁_pos hA₀_pos hW_approx hL_approx
        hnot_straight hθi hθn hΛn_pos hΛ_lt hang_n hang_i
    refine ⟨hangle_clause, ?_⟩
    -- Extract geometric inputs for damping_clause_of_bounds
    let ℓ_i : ℝ := T.path.referenceLog i u
    let ℓ_n : ℝ := T.path.referenceLog n₀ u
    have hM_le : G.constant ≤ M' := hM.trans (le_max_left M 1)
    have hΛj_pos : 0 < T.path.rate j u := G.rates_positive sign j u hroomstart
    have hv_width : |z.im| * T.path.rate j u ≤ M' :=
      ((le_div_iff₀ hΛj_pos).mp (G.angular_width sign j z hz)).trans hM_le
    have hΛi_le_j : T.path.rate i u ≤ T.path.rate j u := by
      rcases eq_or_lt_of_le hji with rfl | hj_lt
      · exact le_rfl
      · exact (G.real_rate_order sign j j i u hroomstart hj_lt).le
    have hvΛi_le : |z.im| * T.path.rate i u ≤ M' :=
      (mul_le_mul_of_nonneg_left hΛi_le_j (abs_nonneg _)).trans hv_width
    have hℓi_le_rate : ℓ_i ≤ M' * T.path.rate i u := by
      have hrb := (G.real_rate_bounds sign j i u hroomstart).1
      have hdiv : ℓ_i / M' ≤ T.path.rate i u :=
        (div_le_div_of_nonneg_left (by linarith [href_i]) G.constant_positive hM_le).trans hrb
      linarith [(div_le_iff₀ hM'_pos).mp hdiv]
    have hΛn_le_poly : T.path.rate n₀ u ≤ M' * ℓ_n ^ (p + 1) := by
      have hrb := (G.real_rate_bounds sign j n₀ u hroomstart).2
      have hlog_pos : 0 < Real.log ℓ_n := Real.log_pos href_n
      have hpow1 : (1 + Real.log ℓ_n) ^ G.polylogPower ≤ (1 + Real.log ℓ_n) ^ p :=
        pow_le_pow_right₀ (by linarith) hpoly
      have hlog_le : 1 + Real.log ℓ_n ≤ ℓ_n := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < ℓ_n by linarith)]
      have hpow2 : (1 + Real.log ℓ_n) ^ p ≤ ℓ_n ^ p :=
        pow_le_pow_left₀ (by linarith) hlog_le p
      calc
        T.path.rate n₀ u ≤ G.constant * ℓ_n * (1 + Real.log ℓ_n) ^ G.polylogPower := hrb
        _ ≤ M' * ℓ_n * (1 + Real.log ℓ_n) ^ G.polylogPower := by gcongr
        _ ≤ M' * ℓ_n * ℓ_n ^ p :=
          mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (by positivity)
        _ = M' * ℓ_n ^ (p + 1) := by rw [pow_succ']; ring
    have hre_i_upper : (B.logarithm i z).re ≤ ℓ_i + 1 := by
      have := (abs_le.mp (G.angular_real sign j i z hji hz)).2
      linarith [herror_one]
    have hre_n_lower : ℓ_n - 1 ≤ (B.logarithm n₀ z).re := by
      have := (abs_le.mp (G.angular_real sign j n₀ z hjn hz)).1
      linarith [herror_one]
    have hre_n_upper : (B.logarithm n₀ z).re ≤ ℓ_n + 1 := by
      have := (abs_le.mp (G.angular_real sign j n₀ z hjn hz)).2
      linarith [herror_one]
    -- Real-part dominance and buffer for W_clk
    have hside_w : 2 + 4 * ∑ l : Fin m, |if l = i then 0 else c₁ l / c₁ i| ≤ G.sideWeight := by
      have hextra := charge_sideWeight_le_fastExtraWeight g
      linarith [hw_extra, T.side_weight_guard]
    have hdom_i : c₁ i / 2 * (B.scale i z).re ≤
        (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re :=
      hH_dom ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside_w hM_le
        hbuf hpoly herr sign j z hji hz hr_dom
    have hxbuf_le : x_buf ≤ ℓ_i := (le_max_right _ _).trans hready_i
    have hbuf_pow_le : (1 + ℓ_i) ^ G.bufferPower ≤ (1 + ℓ_i) ^ p :=
      pow_le_pow_right₀ (by linarith [href_i]) hbuf
    have hscale_i_buf : Real.exp ℓ_i / (1 + ℓ_i) ^ p ≤ (B.scale i z).re := by
      have hden_pos : 0 < (1 + ℓ_i) ^ G.bufferPower := pow_pos (by linarith [href_i]) _
      calc
        Real.exp ℓ_i / (1 + ℓ_i) ^ p ≤ Real.exp ℓ_i / (1 + ℓ_i) ^ G.bufferPower :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hbuf_pow_le
        _ = T.path.scale i u / (1 + ℓ_i) ^ G.bufferPower := rfl
        _ ≤ (B.scale i z).re := G.retained_buffer sign j i z hji hz
    have hR₀_le_scale : 4 * R₀ / A₁ ≤ (B.scale i z).re :=
      (hx_buf ℓ_i hxbuf_le).trans hscale_i_buf
    have hR₀_quarter : R₀ ≤ A₁ / 4 * (B.scale i z).re := by
      have := (div_le_iff₀ hA₁_pos).mp hR₀_le_scale
      linarith
    have hW_re_lower : A₁ / 4 * (B.scale i z).re ≤ W_clk.re := by
      have hrem₁_re : -R₀ ≤ rem₁.re :=
        (neg_le_neg hrem₁_norm).trans (neg_le_of_abs_le (Complex.abs_re_le_norm rem₁))
      have hW_re_eq : W_clk.re = (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re + rem₁.re := by
        rw [hW_clk_eq, Complex.add_re]
      have hc₁_eq : c₁ i = A₁ := rfl
      linarith [hdom_i, hrem₁_re, hR₀_quarter, hc₁_eq]
    have hW_re_pos : 0 < W_clk.re := by
      have hpos_frac : 0 < Real.exp ℓ_i / (1 + ℓ_i) ^ p :=
        div_pos (Real.exp_pos _) (pow_pos (by linarith [href_i]) _)
      have : 0 < A₁ / 4 * (B.scale i z).re :=
        mul_pos (by positivity) (lt_of_lt_of_le hpos_frac hscale_i_buf)
      linarith
    have hA₁_exp_le : A₁ * Real.exp ℓ_i ≤ 4 * (1 + ℓ_i) ^ p * W_clk.re := by
      have hden_pos : 0 < (1 + ℓ_i) ^ p := pow_pos (by linarith [href_i]) _
      have h1 : A₁ / 4 * (Real.exp ℓ_i / (1 + ℓ_i) ^ p) ≤ W_clk.re :=
        (mul_le_mul_of_nonneg_left hscale_i_buf (by positivity)).trans hW_re_lower
      have h2 : A₁ / 4 * Real.exp ℓ_i ≤ W_clk.re * (1 + ℓ_i) ^ p := by
        have hrew : A₁ / 4 * (Real.exp ℓ_i / (1 + ℓ_i) ^ p) =
            (A₁ / 4 * Real.exp ℓ_i) / (1 + ℓ_i) ^ p := by ring
        rw [hrew] at h1
        exact (div_le_iff₀ hden_pos).mp h1
      linarith
    have hxn_two : 1 + Real.log (max 1 (2 / A₀)) ≤ ℓ_n :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hready_n
    have hxn_log : Real.log (2 * A₀) + 2 ≤ ℓ_n :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hready_n
    have hxdamp_le : x_damp ≤ ℓ_n :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hready_n
    exact damping_clause_of_bounds hA₁_pos hA₀_pos hM'1 href_i href_n
      hW_approx hL_approx hvΛ_lower hvΛi_le hℓi_le_rate hΛn_le_poly
      hre_i_upper hre_n_lower hre_n_upper hW_re_pos hA₁_exp_le
      hxn_two hxn_log (hx_damp ℓ_n hxdamp_le)

end Hilbert16.MixedLayers
