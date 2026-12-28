import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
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
import Hilbert16.MixedLayers.SmallCentralPassage.Defs
import Hilbert16.MixedLayers.SmallPreChartData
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
    {g : MixedUnbalancedGeometry A 0} {G : MixedTreeCoefficients S}
    (κ : MixedSmallConstants g G) :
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

private lemma smallClockSideWeight {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (c : Fin 2) :
    4 * ∑ l : Fin m, |if l = g.leadingNode c then 0
      else g.clockRow c l / g.clockRow c (g.leadingNode c)| ≤ fastExtraWeight g := by
  classical
  fin_cases c
  · let s : FastSlotIndex g := ⟨.charge, trivial⟩
    have hexp : ∀ l : Fin m,
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l = g.clockRow 0 l := by
      intro l
      simp [s, fastSlotExponent, fastChargeWeight, MixedUnbalancedGeometry.clockRow]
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
        · rw [abs_div]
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
  · let s : FastSlotIndex g := ⟨.shift, trivial⟩
    have hω : (fastOmega S : ℝ) ≠ 0 := (fastOmega_pos S).ne'
    have hexp : ∀ l : Fin m,
        fastSlotExponent g (fastOmega S : ℝ) 1 s.1 l =
          (fastOmega S : ℝ) * g.clockRow 1 l := by
      intro l
      simp [s, fastSlotExponent, MixedUnbalancedGeometry.clockRow, otherMixedClock]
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
        · rw [abs_div, abs_mul, abs_mul]
          have hr : |g.clockRow 1 (g.leadingNode 1)| ≠ 0 := abs_ne_zero.mpr (g.leading_pos 1).ne'
          have hw : |(fastOmega S : ℝ)| ≠ 0 := abs_ne_zero.mpr hω
          field_simp [hr, hw] <;> nlinarith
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

private lemma primaryNormBound {R : PacketRequest m n k b}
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


/-- A phase near `v Λ` in the principal strip has `v sin θ` at least a fixed fraction of `v² Λ`. -/
private lemma v_mul_sin_lower {v θ Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hθ : θ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hang : |θ - v * Λ| ≤ (1 / 4 : ℝ) * |v| * Λ) :
    (3 / 8 : ℝ) * (v ^ 2 * Λ) ≤ v * Real.sin θ := by
  have hsq : |v| * |v| = v ^ 2 := by rw [abs_mul_abs_self, sq]
  have hvθ : (3 / 4 : ℝ) * (v ^ 2 * Λ) ≤ v * θ := by
    have h1 : v * θ = v ^ 2 * Λ + v * (θ - v * Λ) := by ring
    have h2 : -(|v| * |θ - v * Λ|) ≤ v * (θ - v * Λ) := by
      rw [← abs_mul]
      exact neg_abs_le _
    have h3 : |v| * |θ - v * Λ| ≤ |v| * ((1 / 4 : ℝ) * |v| * Λ) :=
      mul_le_mul_of_nonneg_left hang (abs_nonneg _)
    have h4 : |v| * ((1 / 4 : ℝ) * |v| * Λ) = (1 / 4 : ℝ) * (v ^ 2 * Λ) := by
      rw [← hsq]
      ring
    linarith
  have hπ : 0 < Real.pi := Real.pi_pos
  have hvΛ : 0 ≤ v ^ 2 * Λ := mul_nonneg (sq_nonneg v) hΛ
  have hsin : (2 / Real.pi) * (v * θ) ≤ v * Real.sin θ := by
    rcases lt_trichotomy v 0 with hv | hv | hv
    · have hθ0 : θ ≤ 0 := by
        by_contra h
        push Not at h
        have : v * θ < 0 := mul_neg_of_neg_of_pos hv h
        linarith
      have h1 := Real.mul_le_sin (x := -θ) (by linarith) (by linarith [hθ.1])
      rw [Real.sin_neg] at h1
      have h2 : Real.sin θ ≤ 2 / Real.pi * θ := by linarith
      have h3 := mul_le_mul_of_nonpos_left h2 hv.le
      linarith
    · subst hv
      simp
    · have hθ0 : 0 ≤ θ := by
        by_contra h
        push Not at h
        have : v * θ < 0 := mul_neg_of_pos_of_neg hv h
        linarith
      have h1 := Real.mul_le_sin hθ0 hθ.2.le
      have h3 := mul_le_mul_of_nonneg_left h1 hv.le
      linarith
  have h2π : (3 / 8 : ℝ) ≤ (2 / Real.pi) * (3 / 4) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hπ]
    nlinarith [Real.pi_le_four]
  calc (3 / 8 : ℝ) * (v ^ 2 * Λ) ≤ (2 / Real.pi) * (3 / 4) * (v ^ 2 * Λ) :=
        mul_le_mul_of_nonneg_right h2π hvΛ
    _ = (2 / Real.pi) * ((3 / 4) * (v ^ 2 * Λ)) := by ring
    _ ≤ (2 / Real.pi) * (v * θ) := mul_le_mul_of_nonneg_left hvθ (by positivity)
    _ ≤ v * Real.sin θ := hsin

/-- A phase near `v Λ` has `|v sin θ|` at most a fixed multiple of `v² Λ`. -/
private lemma v_mul_sin_upper {v θ Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hang : |θ - v * Λ| ≤ (1 / 4 : ℝ) * |v| * Λ) :
    |v * Real.sin θ| ≤ (5 / 4 : ℝ) * (v ^ 2 * Λ) := by
  have hθ : |θ| ≤ (5 / 4 : ℝ) * |v| * Λ := by
    have h := abs_sub_abs_le_abs_sub θ (v * Λ)
    rw [abs_mul, abs_of_nonneg hΛ] at h
    linarith
  rw [abs_mul]
  calc |v| * |Real.sin θ| ≤ |v| * |θ| :=
        mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)
    _ ≤ |v| * ((5 / 4 : ℝ) * |v| * Λ) := mul_le_mul_of_nonneg_left hθ (abs_nonneg _)
    _ = (5 / 4 : ℝ) * ((|v| * |v|) * Λ) := by ring
    _ = (5 / 4 : ℝ) * (v ^ 2 * Λ) := by rw [abs_mul_abs_self, sq]

/-- The leading term of a real combination `∑ c_l e^{ρ_l} v sin θ_l` dominates when its phase is principal, all phases
are near `v Λ_l` with nonincreasing `Λ`, and the later moduli are small. -/
private lemma im_sign_core (c : Fin m → ℝ) (lead : Fin m) (hlead_pos : 0 < c lead)
    (hlow : ∀ l, l < lead → c l = 0) (v : ℝ) (ρ θ Λ : Fin m → ℝ)
    (hΛ : ∀ l, 0 ≤ Λ l) (hΛle : ∀ l, lead < l → Λ l ≤ Λ lead)
    (hθ : θ lead ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hang : ∀ l, lead ≤ l → |θ l - v * Λ l| ≤ (1 / 4 : ℝ) * |v| * Λ l)
    (hlater : ∀ l, lead < l →
      Real.exp (ρ l) ≤ (c lead / (64 * ∑ q : Fin m, |c q|)) * Real.exp (ρ lead)) :
    0 ≤ ∑ l : Fin m, c l * (Real.exp (ρ l) * (v * Real.sin (θ l))) := by
  have hSc_pos' : 0 < ∑ q : Fin m, |c q| := by
    have hle : |c lead| ≤ ∑ q : Fin m, |c q| :=
      Finset.single_le_sum (fun q _ => abs_nonneg (c q)) (Finset.mem_univ lead)
    linarith [abs_of_pos hlead_pos]
  obtain ⟨Sc, hSc⟩ : ∃ Sc : ℝ, Sc = ∑ q : Fin m, |c q| := ⟨_, rfl⟩
  have hSc_pos : 0 < Sc := hSc ▸ hSc_pos'
  have hlater' : ∀ l, lead < l → Real.exp (ρ l) ≤ (c lead / (64 * Sc)) * Real.exp (ρ lead) := by
    intro l hl
    rw [hSc]
    exact hlater l hl
  have hΛlead := hΛ lead
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ,
      Y = (c lead / (64 * Sc)) * Real.exp (ρ lead) * ((5 / 4 : ℝ) * (v ^ 2 * Λ lead)) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = c lead * Real.exp (ρ lead) * ((3 / 8 : ℝ) * (v ^ 2 * Λ lead)) :=
    ⟨_, rfl⟩
  have hY_nonneg : 0 ≤ Y := by
    rw [hY]
    positivity
  have hbound : ∀ l, (if l = lead then X else 0) - |c l| * Y ≤
      c l * (Real.exp (ρ l) * (v * Real.sin (θ l))) := by
    intro l
    rcases lt_trichotomy l lead with hlt | heq | hgt
    · rw [if_neg hlt.ne, hlow l hlt]
      simp
    · rw [if_pos heq, heq]
      have hlow' : (3 / 8 : ℝ) * (v ^ 2 * Λ lead) ≤ v * Real.sin (θ lead) :=
        v_mul_sin_lower (hΛ lead) hθ (hang lead le_rfl)
      have h1 := mul_le_mul_of_nonneg_left hlow'
        (mul_nonneg hlead_pos.le (Real.exp_pos (ρ lead)).le)
      have h2 : 0 ≤ |c lead| * Y := mul_nonneg (abs_nonneg _) hY_nonneg
      rw [hX]
      linarith
    · rw [if_neg hgt.ne']
      have hup := v_mul_sin_upper (hΛ l) (hang l hgt.le)
      have hΛl := hΛle l hgt
      have hexpl := hlater' l hgt
      have h1 : |c l * (Real.exp (ρ l) * (v * Real.sin (θ l)))| ≤ |c l| * Y := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hY]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        calc Real.exp (ρ l) * |v * Real.sin (θ l)| ≤
              ((c lead / (64 * Sc)) * Real.exp (ρ lead)) * ((5 / 4 : ℝ) * (v ^ 2 * Λ l)) :=
            mul_le_mul hexpl hup (abs_nonneg _) (by positivity)
          _ ≤ ((c lead / (64 * Sc)) * Real.exp (ρ lead)) * ((5 / 4 : ℝ) * (v ^ 2 * Λ lead)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := mul_le_mul_of_nonneg_left hΛl hv2
            linarith
      have h2 := neg_abs_le (c l * (Real.exp (ρ l) * (v * Real.sin (θ l))))
      linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun l _ => hbound l
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ lead, if_pos (Finset.mem_univ _),
    ← Finset.sum_mul, ← hSc] at hsum
  have hfinal : 0 ≤ X - Sc * Y := by
    rw [hX, hY]
    have hSY : Sc * ((c lead / (64 * Sc)) * Real.exp (ρ lead) * ((5 / 4 : ℝ) * (v ^ 2 * Λ lead))) =
        c lead * Real.exp (ρ lead) * ((5 / 256 : ℝ) * (v ^ 2 * Λ lead)) := by
      field_simp
      ring
    rw [hSY]
    have : 0 ≤ c lead * Real.exp (ρ lead) * (v ^ 2 * Λ lead) := by positivity
    nlinarith
  linarith

/-- On the rooms of the bands up to its leading node, the imaginary part of a primary combination with a positive
leading coefficient has the sign of the angular coordinate: every retained phase lies in the principal strip with
that sign, and the leading term dominates the later ones. -/
private lemma im_primary_sign {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j lead : Fin m} {z : ℂ} (hj : j ≤ lead)
    (hz : z ∈ (G.room sign j).domain) (herr : G.error.value z.re ≤ (1 / 4 : ℝ))
    {c : Space m} (hlead_pos : 0 < c lead) (hlow : ∀ l, l < lead → c l = 0)
    (hgap : ∀ l : Fin m, lead < l →
      2 + Real.log (max 1 (64 * (∑ q : Fin m, |c q|) / c lead)) ≤
        P.referenceLog lead z.re - P.referenceLog l z.re) :
    0 ≤ z.im * (∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z).im := by
  have hroomstart : (G.room sign j).start < z.re := hz.1
  have herr1 : G.error.value z.re ≤ 1 := herr.trans (by norm_num)
  have hrate : ∀ l : Fin m, 0 < P.rate l z.re := fun l =>
    lt_of_lt_of_le (div_pos (by linarith [G.reference_positive sign j l z.re hroomstart])
      G.constant_positive) (G.real_rate_bounds sign j l z.re hroomstart).1
  have hsum_eq : z.im * (∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z).im =
      ∑ l : Fin m, c l * (Real.exp (((G.determination sign j).logarithm l z).re) *
        (z.im * Real.sin (((G.determination sign j).logarithm l z).im))) := by
    rw [Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.im_ofReal_mul]
    simp only [BandDetermination.scale, Complex.exp_im]
    ring
  rw [hsum_eq]
  have hSc_pos : 0 < ∑ q : Fin m, |c q| := by
    have hle : |c lead| ≤ ∑ q : Fin m, |c q| :=
      Finset.single_le_sum (fun q _ => abs_nonneg (c q)) (Finset.mem_univ lead)
    linarith [abs_of_pos hlead_pos]
  refine im_sign_core c lead hlead_pos hlow z.im
    (fun l => ((G.determination sign j).logarithm l z).re)
    (fun l => ((G.determination sign j).logarithm l z).im) (fun l => P.rate l z.re)
    (fun l => (hrate l).le)
    (fun l hl => (G.real_rate_order sign j lead l z.re hroomstart hl).le)
    (retained_phase_principal G hj hz herr) (fun l hl => ?_) (fun l hl => ?_)
  · have h := G.angular_imaginary sign j l z (hj.trans hl) hz
    calc |((G.determination sign j).logarithm l z).im - z.im * P.rate l z.re| ≤
          G.error.value z.re * |z.im| * P.rate l z.re := h
      _ ≤ (1 / 4 : ℝ) * |z.im| * P.rate l z.re :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right herr (abs_nonneg _)) (hrate l).le
  · have hρl : ((G.determination sign j).logarithm l z).re ≤ P.referenceLog l z.re + 1 := by
      have := (abs_le.mp (G.angular_real sign j l z (hj.trans hl.le) hz)).2
      linarith
    have hρlead : P.referenceLog lead z.re - 1 ≤ ((G.determination sign j).logarithm lead z).re := by
      have := (abs_le.mp (G.angular_real sign j lead z hj hz)).1
      linarith
    have hg := hgap l hl
    have hmax_pos : 0 < max 1 (64 * (∑ q : Fin m, |c q|) / c lead) :=
      lt_of_lt_of_le one_pos (le_max_left _ _)
    have hexp : Real.exp (((G.determination sign j).logarithm l z).re) *
        max 1 (64 * (∑ q : Fin m, |c q|) / c lead) ≤
          Real.exp (((G.determination sign j).logarithm lead z).re) := by
      rw [← Real.exp_log hmax_pos, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp (((G.determination sign j).logarithm l z).re) *
        (64 * (∑ q : Fin m, |c q|) / c lead) ≤
          Real.exp (((G.determination sign j).logarithm lead z).re) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le).trans hexp
    have h2 : Real.exp (((G.determination sign j).logarithm l z).re) * (64 * ∑ q : Fin m, |c q|) ≤
        c lead * Real.exp (((G.determination sign j).logarithm lead z).re) := by
      have h3 := mul_le_mul_of_nonneg_left h1 hlead_pos.le
      have h4 : c lead * (Real.exp (((G.determination sign j).logarithm l z).re) *
          (64 * (∑ q : Fin m, |c q|) / c lead)) =
            Real.exp (((G.determination sign j).logarithm l z).re) * (64 * ∑ q : Fin m, |c q|) := by
        field_simp
      linarith
    show Real.exp (((G.determination sign j).logarithm l z).re) ≤
      (c lead / (64 * ∑ q : Fin m, |c q|)) * Real.exp (((G.determination sign j).logarithm lead z).re)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

/-- At an angular coordinate zero all retained phases vanish, so a primary combination with leading node at or after
the band is real. -/
private lemma im_primary_zero {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j lead : Fin m} {z : ℂ} (hj : j ≤ lead)
    (hz : z ∈ (G.room sign j).domain) (hv : z.im = 0)
    {c : Space m} (hlow : ∀ l, l < lead → c l = 0) :
    (∑ l : Fin m, (c l : ℂ) * (G.determination sign j).scale l z).im = 0 := by
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Complex.im_ofReal_mul]
  by_cases hl : l < lead
  · rw [hlow l hl, zero_mul]
  · have hjl : j ≤ l := hj.trans (le_of_not_gt hl)
    have h := G.angular_imaginary sign j l z hjl hz
    simp only [hv, zero_mul, abs_zero, mul_zero, sub_zero] at h
    have hθ : ((G.determination sign j).logarithm l z).im = 0 := abs_nonpos_iff.mp h
    simp only [BandDetermination.scale, Complex.exp_im, hθ, Real.sin_zero, mul_zero]

/-- The angle condition of the polygon from positive real parts and imaginary parts on one side of `∓ 1/8`. -/
private lemma polygon_angle_of_im {L W : ℂ} (hL : 0 < L.re) (hW : 0 < W.re)
    (him : (-(1 / 8 : ℝ) ≤ L.im ∧ -(1 / 8 : ℝ) ≤ W.im) ∨ (L.im ≤ 1 / 8 ∧ W.im ≤ 1 / 8)) :
    -1 * (‖L‖ + ‖W‖) < (W * (starRingEnd ℂ) L).re := by
  have hre : (W * (starRingEnd ℂ) L).re = W.re * L.re + W.im * L.im := by
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have hLn := abs_le.mp (Complex.abs_im_le_norm L)
  have hWn := abs_le.mp (Complex.abs_im_le_norm W)
  have hLre : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hprod : -(‖L‖ + ‖W‖) / 8 ≤ W.im * L.im := by
    rcases him with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases le_or_gt 0 L.im with h3 | h3 <;> rcases le_or_gt 0 W.im with h4 | h4 <;>
    nlinarith [norm_nonneg L, norm_nonneg W]
  have hpos : 0 < W.re * L.re := mul_pos hW hL
  rw [hre]
  linarith

/-- Exponentials beat a fixed polynomial with a linear factor. -/
private lemma poly_le_exp_eventually (a K c₂ C₁ : ℝ) (q : ℕ) (ha : 0 < a) (hK : 0 ≤ K)
    (hC₁ : 0 ≤ C₁) :
    ∃ X : ℝ, 1 ≤ X ∧ ∀ x ≥ X, K * (x + c₂) * C₁ * (1 + x) ^ q ≤ a * Real.exp x := by
  obtain ⟨x₀, hx₀1, hx₀⟩ := exp_ge_mul_pow_eventually (q + 1) (K * C₁ * 2 ^ (q + 2) / a)
  refine ⟨max x₀ (max 1 c₂), le_trans (le_max_left _ _) (le_max_right _ _), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxc : c₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hxx₀ : x₀ ≤ x := le_trans (le_max_left _ _) hx
  have hKC : 0 ≤ K * C₁ := mul_nonneg hK hC₁
  have h1 : x + c₂ ≤ 2 * x := by linarith
  have h2 : (1 + x) ^ q ≤ (2 * x) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) q
  have hc₂x : 0 ≤ x + c₂ ∨ x + c₂ < 0 := le_or_gt 0 (x + c₂)
  have h3 : K * (x + c₂) * C₁ * (1 + x) ^ q ≤ K * C₁ * ((2 * x) * (2 * x) ^ q) := by
    rcases hc₂x with hnn | hneg
    · have := mul_le_mul h1 h2 (by positivity) (by linarith)
      calc K * (x + c₂) * C₁ * (1 + x) ^ q = (K * C₁) * ((x + c₂) * (1 + x) ^ q) := by ring
        _ ≤ (K * C₁) * ((2 * x) * (2 * x) ^ q) := mul_le_mul_of_nonneg_left this hKC
    · have hneg' : K * (x + c₂) * C₁ * (1 + x) ^ q ≤ 0 := by
        have : (x + c₂) * (1 + x) ^ q ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg.le (by positivity)
        calc K * (x + c₂) * C₁ * (1 + x) ^ q = (K * C₁) * ((x + c₂) * (1 + x) ^ q) := by ring
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hKC this
      have : 0 ≤ K * C₁ * ((2 * x) * (2 * x) ^ q) := by positivity
      linarith
  have h4 : K * C₁ * ((2 * x) * (2 * x) ^ q) =
      (K * C₁ * 2 ^ (q + 2) / a) * x ^ (q + 1) * (a / 2) := by
    rw [mul_pow, pow_succ, pow_succ, pow_succ]
    field_simp
  have h5 := hx₀ x hxx₀
  have h6 : (K * C₁ * 2 ^ (q + 2) / a) * x ^ (q + 1) * (a / 2) ≤ Real.exp x * (a / 2) :=
    mul_le_mul_of_nonneg_right h5 (by positivity)
  have h7 : Real.exp x * (a / 2) ≤ a * Real.exp x := by nlinarith [Real.exp_pos x]
  linarith

/- Proof sketch. Notation as in `fastCentral_cover_clocks`: `L = S₀ + rem₀`, `W = S₁ + rem₁`, `S_c = ∑ l, c_c l · Z_l`,
`i₀ = g.leadingNode 0 < i₁ = g.leadingNode 1`, `x_i = T.path.referenceLog i z.re`, `v = z.im`, `Λ_i = T.path.rate i z.re`.
Angle. For `l ≥ j`, `Im log Z_l ∈ (-π/2, π/2)` (cosine positive: `G.retained_buffer`) and `|Im log Z_l - v Λ_l| ≤
err |v| Λ_l` (`G.angular_imaginary`), so `Im Z_l = ‖Z_l‖ sin (Im log Z_l)` has the sign of `v`, with
`|Im Z_l| ≤ (1 + err) |v| Λ_l ‖Z_l‖` and `|Im Z_i| ≥ (2/π)(1 - err) |v| Λ_i ‖Z_i‖`. Since `Λ_l < Λ_i` for `i < l`
(`G.real_rate_order`) and `‖Z_l‖ / ‖Z_i‖ ≤ e^{2 - g₀}` (gap thresholds), the leading term dominates and
`sgn v · Im S_c ≥ 0` for both clocks; with `|Im rem_c| ≤ 1/8` (`κ.clock_im_small`) this gives `sgn v · Im L ≥ -1/8` and
`sgn v · Im W ≥ -1/8`. With `Re L, Re W > 0` (primary dominance and buffer): if `Im W Im L ≥ 0` then
`Re (W conj L) > 0`, otherwise one imaginary part has modulus `≤ 1/8` and `Re (W conj L) ≥ -(‖L‖ + ‖W‖) / 8`.
Damping. `Re W ≥ (A₁/2) e^{x_{i₁}} / (1 + x_{i₁})^p - R₀`, `‖W‖ ≤ b₁ e^{x_{i₁}} + R₀`, `log ‖L‖ ≤ x_{i₀} + log (b₀ + R₀)`,
`‖L‖ ≥ (A₀/2) e^{x_{i₀} - 1}` and `x_{i₁} ≤ x_{i₀}`, so `K₁ (log ‖L‖ + 1) ‖W‖ < ‖L‖ Re W` once `x_{i₀}, x_{i₁}` are large. -/
/-- Up to the leading band of the dominant clock, far room points of chart-room tests satisfy the angle and damping
conditions of the polygon with offset constant `K₁`. Source: `08-mixed.tex:128–206,261–290`. -/
theorem smallCentral_cover_angles {G : MixedTreeCoefficients S} {A : PrimitiveFlagMap (.mixed S C) D}
    (g : MixedUnbalancedGeometry A 0) (κ : MixedSmallConstants g G) (K₁ : ℝ) :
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
                              j ≤ g.leadingNode 0 →
                                z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
                                  -1 * (‖((fastChartData A).point (T.input z)).1.1‖ +
                                        ‖((fastChartData A).point (T.input z)).1.2‖) <
                                      (((fastChartData A).point (T.input z)).1.2 *
                                        (starRingEnd ℂ) ((fastChartData A).point (T.input z)).1.1).re ∧
                                    K₁ * (Real.log ‖((fastChartData A).point (T.input z)).1.1‖ + 1) *
                                        ‖((fastChartData A).point (T.input z)).1.2‖ <
                                      ‖((fastChartData A).point (T.input z)).1.1‖ *
                                          ((fastChartData A).point (T.input z)).1.2.re +
                                        1 * (‖((fastChartData A).point (T.input z)).1.1‖ +
                                          ‖((fastChartData A).point (T.input z)).1.2‖) := by
  intro W hW M p ε
  let i₀ : Fin m := g.leadingNode 0
  let i₁ : Fin m := g.leadingNode 1
  have hi₀₁ : i₀ < i₁ := by
    simpa [i₀, i₁, otherMixedClock] using g.dominant_earlier
  have hm : 0 < m := Nat.zero_lt_of_lt i₀.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let c₀ : Space m := g.clockRow 0
  let c₁ : Space m := g.clockRow 1
  let A₀ : ℝ := c₀ i₀
  let A₁ : ℝ := c₁ i₁
  have hA₀ : 0 < A₀ := g.leading_pos 0
  have hA₁ : 0 < A₁ := g.leading_pos 1
  have hlow₀ : ∀ l, l < i₀ → c₀ l = 0 := g.leading_before 0
  have hlow₁ : ∀ l, l < i₁ → c₁ l = 0 := g.leading_before 1
  obtain ⟨R₀, hR₀, hclock⟩ := exists_clock_box_bound κ
  let b₀ : ℝ := (∑ l : Fin m, |c₀ l|) * Real.exp 1
  let b₁ : ℝ := (∑ l : Fin m, |c₁ l|) * Real.exp 1
  have hb₀ : 0 ≤ b₀ := by positivity
  have hb₁ : 0 ≤ b₁ := by positivity
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ℝ, ∀ u ≥ u₀, ε.value u ≤ 1 / 4 :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds (by norm_num)))
  obtain ⟨H₀, hH₀, hdom₀⟩ := chart_primary_dominance (C := D) c₀ i₀ hA₀ hlow₀ M p ε
  obtain ⟨H₁, hH₁, hdom₁⟩ := chart_primary_dominance (C := D) c₁ i₁ hA₁ hlow₁ M p ε
  obtain ⟨xb₀, -, hxb₀⟩ := exp_div_one_add_pow_eventually_ge_local p (4 * R₀ / A₀)
  obtain ⟨xb₁, -, hxb₁⟩ := exp_div_one_add_pow_eventually_ge_local p (4 * R₀ / A₁)
  obtain ⟨xn, -, hxn⟩ := exp_div_one_add_pow_eventually_ge_local p (4 / A₀)
  let C₁ : ℝ := (b₁ + R₀) * (4 / A₁)
  let c₂ : ℝ := Real.log (b₀ + R₀) + 1
  have hC₁ : 0 ≤ C₁ := by positivity
  obtain ⟨xd, -, hxd⟩ :=
    poly_le_exp_eventually (A₀ / 4) (max K₁ 0) c₂ C₁ (p + p) (by positivity) (le_max_right _ _) hC₁
  let g₀ : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₀ q|) / A₀))
  let g₁ : ℝ := 2 + Real.log (max 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁))
  have hg₀ : 0 ≤ g₀ := by
    have := Real.log_nonneg (le_max_left 1 (64 * (∑ q : Fin m, |c₀ q|) / A₀))
    linarith
  have hg₁ : 0 ≤ g₁ := by
    have := Real.log_nonneg (le_max_left 1 (64 * (∑ q : Fin m, |c₁ q|) / A₁))
    linarith
  let Hgap₀ : RateThreshold m := ⟨laterGapComparisons m i₀ g₀⟩
  let Hgap₁ : RateThreshold m := ⟨laterGapComparisons m i₁ g₁⟩
  let x₀min : ℝ := max xb₀ (max xn (max xd 0))
  let Hlogs : RateThreshold m :=
    ⟨[(.logarithm last, Real.exp u₀), (.logarithm i₀, x₀min), (.logarithm i₁, max xb₁ 0)]⟩
  have hHlogs : ∀ e ∈ Hlogs.comparisons, ChartComparison e := by
    intro e he
    simp only [Hlogs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · exact Or.inl ⟨last, rfl⟩
    · exact Or.inl ⟨i₀, rfl⟩
    · exact Or.inl ⟨i₁, rfl⟩
  refine ⟨thresholdJoin H₀ (thresholdJoin H₁ (thresholdJoin Hlogs (thresholdJoin Hgap₀ Hgap₁))),
    thresholdJoin_comparisons hH₀ (thresholdJoin_comparisons hH₁
      (thresholdJoin_comparisons hHlogs
        (thresholdJoin_comparisons laterGapComparisons_chart laterGapComparisons_chart))), ?_⟩
  intro T hbox hrooms hM hbuf hpoly herr sign j z hji hz hr
  simp only [ready_thresholdJoin] at hr
  rcases hr with ⟨hr₀, hr₁, hrlogs, hrgap₀, hrgap₁⟩
  let G := T.geometry
  let B := G.determination sign j
  let u := z.re
  have hji₁ : j ≤ i₁ := hji.trans hi₀₁.le
  have hroomstart : (G.room sign j).start < u := hz.1
  have hstart : T.path.start < u := by
    have hcommon : G.commonStart < u := by
      rw [← G.common_start sign j]
      exact hroomstart
    exact lt_of_le_of_lt G.path_start hcommon
  have hready_last : Real.exp u₀ ≤ T.path.referenceLog last u :=
    hrlogs (.logarithm last, Real.exp u₀) (by simp [Hlogs])
  have hready₀ : x₀min ≤ T.path.referenceLog i₀ u :=
    hrlogs (.logarithm i₀, x₀min) (by simp [Hlogs])
  have hready₁ : max xb₁ 0 ≤ T.path.referenceLog i₁ u :=
    hrlogs (.logarithm i₁, max xb₁ 0) (by simp [Hlogs])
  have hlast : T.path.smallestNode = last := by
    apply Fin.ext
    simp only [last]
    have hs := T.path.smallest_last
    omega
  rw [← hlast, T.path.smallest_log u hstart, Real.exp_le_exp] at hready_last
  have herr_q : G.error.value u ≤ 1 / 4 := (herr u).trans (hu₀ u hready_last)
  have herr_one : G.error.value u ≤ 1 := herr_q.trans (by norm_num)
  have hgap₀ := ready_laterGapComparisons hrgap₀
  have hgap₁ := ready_laterGapComparisons hrgap₁
  have hgap₁_le : ∀ l, i₁ < l → T.path.referenceLog l u ≤ T.path.referenceLog i₁ u := by
    intro l hl
    linarith [hgap₁ l hl]
  let x₀ : ℝ := T.path.referenceLog i₀ u
  let x₁ : ℝ := T.path.referenceLog i₁ u
  have hx₀b : xb₀ ≤ x₀ := (le_max_left _ _).trans hready₀
  have hx₀n : xn ≤ x₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hready₀
  have hx₀d : xd ≤ x₀ :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hready₀
  have hx₀0 : 0 ≤ x₀ :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hready₀
  have hx₁b : xb₁ ≤ x₁ := (le_max_left _ _).trans hready₁
  have hx₁0 : 0 ≤ x₁ := (le_max_right _ _).trans hready₁
  have hx₁₀ : x₁ ≤ x₀ := by linarith [hgap₀ i₁ hi₀₁]
  -- side weights and dominance
  have hside₀ : 2 + 4 * ∑ l : Fin m, |if l = i₀ then 0 else c₀ l / c₀ i₀| ≤ G.sideWeight := by
    have hratio := smallClockSideWeight g 0
    have h0 : 2 + 4 * ∑ l : Fin m,
        |if l = g.leadingNode 0 then 0 else g.clockRow 0 l / g.clockRow 0 (g.leadingNode 0)| ≤
        2 + fastExtraWeight g := by linarith
    exact h0.trans (hW.trans T.side_weight_guard)
  have hside₁ : 2 + 4 * ∑ l : Fin m, |if l = i₁ then 0 else c₁ l / c₁ i₁| ≤ G.sideWeight := by
    have hratio := smallClockSideWeight g 1
    have h1 : 2 + 4 * ∑ l : Fin m,
        |if l = g.leadingNode 1 then 0 else g.clockRow 1 l / g.clockRow 1 (g.leadingNode 1)| ≤
        2 + fastExtraWeight g := by linarith
    exact h1.trans (hW.trans T.side_weight_guard)
  have hdom₀' : A₀ / 2 * (B.scale i₀ z).re ≤ (∑ l : Fin m, (c₀ l : ℂ) * B.scale l z).re :=
    hdom₀ ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside₀ hM
      hbuf hpoly herr sign j z hji hz hr₀
  have hdom₁' : A₁ / 2 * (B.scale i₁ z).re ≤ (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re :=
    hdom₁ ((fastExtension D).restrict κ.radius κ.radius_pos) T hrooms hside₁ hM
      hbuf hpoly herr sign j z hji₁ hz hr₁
  -- the clocks as sums over the band scales
  have hbg : ∀ l, B.background z l = (fastExtension D).background (T.ordinary.value z) l :=
    hrooms.1 sign j z hz
  have hscales : ∀ l, flagScales (fastExtension D) (T.input z) l = B.scale l z :=
    fun l => flagScales_input_eq_scale (fastExtension D) T hz hbg l
  have hord_input : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
    funext q
    dsimp [complexOrdinaryPart, PacketTest.input]
    exact Fin.append_left _ _ q
  set Lc : ℂ := ((fastChartData A).point (T.input z)).1.1 with hLc
  set Wc : ℂ := ((fastChartData A).point (T.input z)).1.2 with hWc
  let rem₀ : ℂ := ((fastChartData A).clock 0).value (T.ordinary.value z)
  let rem₁ : ℂ := ((fastChartData A).clock 1).value (T.ordinary.value z)
  let S₀ : ℂ := ∑ l : Fin m, (c₀ l : ℂ) * B.scale l z
  let S₁ : ℂ := ∑ l : Fin m, (c₁ l : ℂ) * B.scale l z
  have hq₀ : Lc = S₀ + rem₀ := by
    dsimp [Lc, S₀, MixedChartData.point, flagComplexClock, rem₀]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 0, hscales l]
    rfl
  have hq₁ : Wc = S₁ + rem₁ := by
    dsimp [Wc, S₁, MixedChartData.point, flagComplexClock, rem₁]
    rw [hord_input]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    rw [g.primary_eq 1, hscales l]
    rfl
  have hwbox : T.ordinary.value z ∈ κ.box := hbox sign j z hz
  have hrem₀ : ‖rem₀‖ ≤ R₀ := hclock _ hwbox 0
  have hrem₁ : ‖rem₁‖ ≤ R₀ := hclock _ hwbox 1
  have him₀ : |rem₀.im| ≤ 1 / 8 := κ.clock_im_small _ hwbox 0
  have him₁ : |rem₁.im| ≤ 1 / 8 := κ.clock_im_small _ hwbox 1
  -- real parts
  have hpow₀ : (1 + x₀) ^ G.bufferPower ≤ (1 + x₀) ^ p := pow_le_pow_right₀ (by linarith) hbuf
  have hpow₁ : (1 + x₁) ^ G.bufferPower ≤ (1 + x₁) ^ p := pow_le_pow_right₀ (by linarith) hbuf
  have hscale₀ : Real.exp x₀ / (1 + x₀) ^ p ≤ (B.scale i₀ z).re := by
    have hbuf₀ := G.retained_buffer sign j i₀ z hji hz
    have hquot := div_le_div_of_nonneg_left (Real.exp_pos x₀).le (pow_pos (by linarith) _) hpow₀
    have hscale_eq : T.path.scale i₀ u = Real.exp x₀ := rfl
    rw [hscale_eq] at hbuf₀
    exact hquot.trans hbuf₀
  have hscale₁ : Real.exp x₁ / (1 + x₁) ^ p ≤ (B.scale i₁ z).re := by
    have hbuf₁ := G.retained_buffer sign j i₁ z hji₁ hz
    have hquot := div_le_div_of_nonneg_left (Real.exp_pos x₁).le (pow_pos (by linarith) _) hpow₁
    have hscale_eq : T.path.scale i₁ u = Real.exp x₁ := rfl
    rw [hscale_eq] at hbuf₁
    exact hquot.trans hbuf₁
  have hrem₀_re : -R₀ ≤ rem₀.re := (abs_le.mp ((Complex.abs_re_le_norm rem₀).trans hrem₀)).1
  have hrem₁_re : -R₀ ≤ rem₁.re := (abs_le.mp ((Complex.abs_re_le_norm rem₁).trans hrem₁)).1
  have hR₀₀ : R₀ ≤ A₀ / 4 * (Real.exp x₀ / (1 + x₀) ^ p) := by
    have h := (div_le_iff₀ hA₀).mp (hxb₀ x₀ hx₀b)
    linarith
  have hR₀₁ : R₀ ≤ A₁ / 4 * (Real.exp x₁ / (1 + x₁) ^ p) := by
    have h := (div_le_iff₀ hA₁).mp (hxb₁ x₁ hx₁b)
    linarith
  have hfrac₀ : 0 < Real.exp x₀ / (1 + x₀) ^ p := div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  have hfrac₁ : 0 < Real.exp x₁ / (1 + x₁) ^ p := div_pos (Real.exp_pos _) (pow_pos (by linarith) _)
  have hL_re : A₀ / 4 * (Real.exp x₀ / (1 + x₀) ^ p) ≤ Lc.re := by
    rw [hq₀, Complex.add_re]
    have h := mul_le_mul_of_nonneg_left hscale₀ (by positivity : 0 ≤ A₀ / 2)
    have hS : (∑ l : Fin m, (c₀ l : ℂ) * B.scale l z).re = S₀.re := rfl
    linarith
  have hW_re : A₁ / 4 * (Real.exp x₁ / (1 + x₁) ^ p) ≤ Wc.re := by
    rw [hq₁, Complex.add_re]
    have h := mul_le_mul_of_nonneg_left hscale₁ (by positivity : 0 ≤ A₁ / 2)
    have hS : (∑ l : Fin m, (c₁ l : ℂ) * B.scale l z).re = S₁.re := rfl
    linarith
  have hLre_pos : 0 < Lc.re := lt_of_lt_of_le (by positivity) hL_re
  have hWre_pos : 0 < Wc.re := lt_of_lt_of_le (by positivity) hW_re
  refine ⟨?_, ?_⟩
  · -- the angle condition
    have hs₀ : 0 ≤ z.im * S₀.im := im_primary_sign (c := c₀) (lead := i₀) G hji hz herr_q hA₀ hlow₀ hgap₀
    have hs₁ : 0 ≤ z.im * S₁.im :=
      im_primary_sign (c := c₁) (lead := i₁) G hji₁ hz herr_q hA₁ hlow₁ hgap₁
    have hLim : Lc.im = S₀.im + rem₀.im := by rw [hq₀, Complex.add_im]
    have hWim : Wc.im = S₁.im + rem₁.im := by rw [hq₁, Complex.add_im]
    have him₀' := abs_le.mp him₀
    have him₁' := abs_le.mp him₁
    apply polygon_angle_of_im hLre_pos hWre_pos
    rcases lt_trichotomy z.im 0 with hv | hv | hv
    · right
      have h0 : S₀.im ≤ 0 := by
        by_contra h
        push Not at h
        have := mul_neg_of_neg_of_pos hv h
        linarith only [this, hs₀]
      have h1 : S₁.im ≤ 0 := by
        by_contra h
        push Not at h
        have := mul_neg_of_neg_of_pos hv h
        linarith only [this, hs₁]
      exact ⟨by rw [hLim]; linarith only [h0, him₀'.2], by rw [hWim]; linarith only [h1, him₁'.2]⟩
    · left
      have h0 : S₀.im = 0 := im_primary_zero (c := c₀) G hji hz hv hlow₀
      have h1 : S₁.im = 0 := im_primary_zero (c := c₁) G hji₁ hz hv hlow₁
      exact ⟨by rw [hLim]; linarith only [h0, him₀'.1], by rw [hWim]; linarith only [h1, him₁'.1]⟩
    · left
      have h0 : 0 ≤ S₀.im := by
        by_contra h
        push Not at h
        have := mul_neg_of_pos_of_neg hv h
        linarith only [this, hs₀]
      have h1 : 0 ≤ S₁.im := by
        by_contra h
        push Not at h
        have := mul_neg_of_pos_of_neg hv h
        linarith only [this, hs₁]
      exact ⟨by rw [hLim]; linarith only [h0, him₀'.1], by rw [hWim]; linarith only [h1, him₁'.1]⟩
  · -- the damping condition
    have hS₁n : ‖S₁‖ ≤ b₁ * Real.exp x₁ := by
      have h := primaryNormBound T i₁ c₁ hlow₁ hji₁ hz herr_one hgap₁_le
      simpa [S₁, b₁, FreePath.scale] using h
    have hexp₁ : 1 ≤ Real.exp x₁ := Real.one_le_exp_iff.mpr hx₁0
    have hexp₀ : 1 ≤ Real.exp x₀ := Real.one_le_exp_iff.mpr hx₀0
    have hWn : ‖Wc‖ ≤ (b₁ + R₀) * Real.exp x₁ := by
      rw [hq₁]
      calc ‖S₁ + rem₁‖ ≤ ‖S₁‖ + ‖rem₁‖ := norm_add_le _ _
        _ ≤ b₁ * Real.exp x₁ + R₀ * Real.exp x₁ := by
          have : R₀ ≤ R₀ * Real.exp x₁ := le_mul_of_one_le_right (by linarith only [hR₀]) hexp₁
          linarith only [hS₁n, hrem₁, this]
        _ = (b₁ + R₀) * Real.exp x₁ := by ring
    have hgap₀_le : ∀ l, i₀ < l → T.path.referenceLog l u ≤ T.path.referenceLog i₀ u := by
      intro l hl
      linarith only [hgap₀ l hl, hg₀]
    have hS₀n : ‖S₀‖ ≤ b₀ * Real.exp x₀ := by
      have h := primaryNormBound T i₀ c₀ hlow₀ hji hz herr_one hgap₀_le
      simpa [S₀, b₀, FreePath.scale] using h
    have hLn : ‖Lc‖ ≤ (b₀ + R₀) * Real.exp x₀ := by
      rw [hq₀]
      calc ‖S₀ + rem₀‖ ≤ ‖S₀‖ + ‖rem₀‖ := norm_add_le _ _
        _ ≤ b₀ * Real.exp x₀ + R₀ * Real.exp x₀ := by
          have : R₀ ≤ R₀ * Real.exp x₀ := le_mul_of_one_le_right (by linarith only [hR₀]) hexp₀
          linarith only [hS₀n, hrem₀, this]
        _ = (b₀ + R₀) * Real.exp x₀ := by ring
    have hLre_le : Lc.re ≤ ‖Lc‖ := Complex.re_le_norm Lc
    have hL_one : 1 ≤ ‖Lc‖ := by
      have h := hxn x₀ hx₀n
      have h' : 1 ≤ A₀ / 4 * (Real.exp x₀ / (1 + x₀) ^ p) := by
        have := (div_le_iff₀ hA₀).mp h
        linarith only [this]
      linarith only [h', hL_re, hLre_le]
    have hLn_pos : 0 < ‖Lc‖ := by linarith only [hL_one]
    have hbR₀ : 0 < b₀ + R₀ := by linarith only [hb₀, hR₀]
    have hlogL : Real.log ‖Lc‖ ≤ x₀ + Real.log (b₀ + R₀) := by
      calc Real.log ‖Lc‖ ≤ Real.log ((b₀ + R₀) * Real.exp x₀) := Real.log_le_log hLn_pos hLn
        _ = x₀ + Real.log (b₀ + R₀) := by
          rw [Real.log_mul hbR₀.ne' (Real.exp_pos x₀).ne', Real.log_exp]
          ring
    have hlog_pos : 0 < Real.log ‖Lc‖ + 1 := by
      have := Real.log_nonneg hL_one
      linarith only [this]
    -- the modulus of `W` against its real part
    have hexp₁W : Real.exp x₁ ≤ (4 / A₁) * (1 + x₁) ^ p * Wc.re := by
      have hden : 0 < (1 + x₁) ^ p := pow_pos (by linarith only [hx₁0]) _
      have h1 : A₁ / 4 * Real.exp x₁ ≤ Wc.re * (1 + x₁) ^ p := by
        have : A₁ / 4 * (Real.exp x₁ / (1 + x₁) ^ p) = (A₁ / 4 * Real.exp x₁) / (1 + x₁) ^ p := by ring
        rw [this] at hW_re
        exact (div_le_iff₀ hden).mp hW_re
      have h2 : (4 / A₁) * (A₁ / 4 * Real.exp x₁) = Real.exp x₁ := by field_simp
      calc Real.exp x₁ = (4 / A₁) * (A₁ / 4 * Real.exp x₁) := h2.symm
        _ ≤ (4 / A₁) * (Wc.re * (1 + x₁) ^ p) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (4 / A₁) * (1 + x₁) ^ p * Wc.re := by ring
    have hpow₁₀ : (1 + x₁) ^ p ≤ (1 + x₀) ^ p := pow_le_pow_left₀ (by linarith only [hx₁0]) (by linarith only [hx₁₀]) p
    have hWn' : ‖Wc‖ ≤ C₁ * (1 + x₀) ^ p * Wc.re := by
      calc ‖Wc‖ ≤ (b₁ + R₀) * Real.exp x₁ := hWn
        _ ≤ (b₁ + R₀) * ((4 / A₁) * (1 + x₁) ^ p * Wc.re) :=
          mul_le_mul_of_nonneg_left hexp₁W (by linarith only [hb₁, hR₀])
        _ ≤ (b₁ + R₀) * ((4 / A₁) * (1 + x₀) ^ p * Wc.re) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith only [hb₁, hR₀])
          apply mul_le_mul_of_nonneg_right _ hWre_pos.le
          exact mul_le_mul_of_nonneg_left hpow₁₀ (by positivity)
        _ = C₁ * (1 + x₀) ^ p * Wc.re := by ring
    -- exponential beats the polynomial
    have hpoly' := hxd x₀ hx₀d
    have hden₀ : 0 < (1 + x₀) ^ p := pow_pos (by linarith only [hx₀0]) _
    have hkey : max K₁ 0 * (x₀ + c₂) * C₁ * (1 + x₀) ^ p ≤ ‖Lc‖ := by
      have h1 : max K₁ 0 * (x₀ + c₂) * C₁ * (1 + x₀) ^ p * (1 + x₀) ^ p ≤ A₀ / 4 * Real.exp x₀ := by
        have : (1 + x₀) ^ (p + p) = (1 + x₀) ^ p * (1 + x₀) ^ p := pow_add _ _ _
        rw [this] at hpoly'
        linarith only [hpoly']
      have h2 : max K₁ 0 * (x₀ + c₂) * C₁ * (1 + x₀) ^ p ≤ A₀ / 4 * (Real.exp x₀ / (1 + x₀) ^ p) := by
        rw [mul_div_assoc', le_div_iff₀ hden₀]
        linarith only [h1]
      linarith only [h2, hL_re, hLre_le]
    have hK₁ : K₁ * (Real.log ‖Lc‖ + 1) ≤ max K₁ 0 * (x₀ + c₂) := by
      calc K₁ * (Real.log ‖Lc‖ + 1) ≤ max K₁ 0 * (Real.log ‖Lc‖ + 1) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hlog_pos.le
        _ ≤ max K₁ 0 * (x₀ + c₂) := by
            apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
            show Real.log ‖Lc‖ + 1 ≤ x₀ + (Real.log (b₀ + R₀) + 1)
            linarith only [hlogL]
    have hmain : K₁ * (Real.log ‖Lc‖ + 1) * ‖Wc‖ ≤ ‖Lc‖ * Wc.re := by
      rcases le_or_gt (K₁ * (Real.log ‖Lc‖ + 1)) 0 with hneg | hpos
      · have h1 : K₁ * (Real.log ‖Lc‖ + 1) * ‖Wc‖ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hneg (norm_nonneg _)
        have h2 : 0 ≤ ‖Lc‖ * Wc.re := mul_nonneg (norm_nonneg _) hWre_pos.le
        linarith only [h1, h2]
      · calc K₁ * (Real.log ‖Lc‖ + 1) * ‖Wc‖ ≤
              max K₁ 0 * (x₀ + c₂) * (C₁ * (1 + x₀) ^ p * Wc.re) :=
            mul_le_mul hK₁ hWn' (norm_nonneg _) (by linarith only [hpos, hK₁])
          _ = (max K₁ 0 * (x₀ + c₂) * C₁ * (1 + x₀) ^ p) * Wc.re := by ring
          _ ≤ ‖Lc‖ * Wc.re := mul_le_mul_of_nonneg_right hkey hWre_pos.le
    have hextra : 0 < 1 * (‖Lc‖ + ‖Wc‖) := by
      have := norm_nonneg Wc
      linarith only [this, hL_one]
    linarith only [hmain, hextra]

end Hilbert16.MixedLayers
