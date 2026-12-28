import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Analytic
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Phase
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PresentationArgumentSmallBox
import Hilbert16.Retest.PrefixSupport
noncomputable section

namespace Hilbert16.MixedLayers.RatioCorrections

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

private theorem exponentOfCoordinates_neg_of_leading {m : ℕ} {v : Space m} {j : Fin m}
    (hj : v j < 0) (hzero : ∀ l, l < j → v l = 0) : exponentOfCoordinates m v < 0 := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    rw [← exponentOfCoordinates_zero (m + 1)]
    change toLex (v 0, exponentOfCoordinates m (Fin.tail v)) <
      toLex (0, exponentOfCoordinates m 0)
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases hj0 : j = 0
    · exact Or.inl (by simpa [hj0] using hj)
    · have hjpos : 0 < j.val := by
        have hjne : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
        omega
      have hzeroHead : v 0 = 0 := hzero 0 (by exact hjpos)
      let j' : Fin m := ⟨j.val - 1, by omega⟩
      have hj' : j'.succ = j := by
        apply Fin.ext
        dsimp [j']
        omega
      refine Or.inr ⟨?_, ?_⟩
      · simp [hzeroHead]
      · rw [exponentOfCoordinates_zero m]
        exact ih (v := Fin.tail v) (j := j')
          (by simpa only [Fin.tail, hj'] using hj) (by
            intro l hl
            apply hzero l.succ
            rw [← hj']
            exact Fin.succ_lt_succ_iff.mpr hl)

private theorem flagFirstIndex_eq_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) :
    flagFirstIndex ν = Nat.find h := by
  classical
  simp only [flagFirstIndex]
  exact dif_pos h

private theorem flagFirstIndex_lt_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) : flagFirstIndex ν < m := by
  rw [flagFirstIndex_eq_of_exists h]
  exact (Nat.find_spec h).1

private theorem flagFirstIndex_ne_zero_of_exists {m : ℕ} {ν : Space m}
    (h : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0) {hf : flagFirstIndex ν < m} :
    ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := by
  have hidx : (⟨flagFirstIndex ν, hf⟩ : Fin m) = ⟨Nat.find h, (Nat.find_spec h).1⟩ := by
    apply Fin.ext
    exact flagFirstIndex_eq_of_exists h
  intro hzero
  exact (Nat.find_spec h).2 (by rwa [hidx] at hzero)

private theorem flagFirstIndex_zero_of_lt {m : ℕ} {ν : Space m} {l : ℕ} (hl : l < m)
    (h : l < flagFirstIndex ν) : ν ⟨l, hl⟩ = 0 := by
  classical
  by_contra hne
  have hex : ∃ l' : ℕ, ∃ hl' : l' < m, ν ⟨l', hl'⟩ ≠ 0 := ⟨l, hl, hne⟩
  rw [flagFirstIndex_eq_of_exists hex] at h
  exact Nat.find_min hex h ⟨hl, hne⟩

private theorem flagFirstIndex_lt_of_pos {m : ℕ} {ν : Space m}
    (hpos : 0 < exponentOfCoordinates m ν) : flagFirstIndex ν < m := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  exact flagFirstIndex_lt_of_exists hex

private theorem flagFirstIndex_pos {m : ℕ} {ν : Space m} (hpos : 0 < exponentOfCoordinates m ν)
    {hf : flagFirstIndex ν < m} : 0 < ν ⟨flagFirstIndex ν, hf⟩ := by
  have hne : ν = 0 → False := by
    intro h0
    rw [h0, exponentOfCoordinates_zero] at hpos
    exact lt_irrefl _ hpos
  have hex : ∃ l : ℕ, ∃ hl : l < m, ν ⟨l, hl⟩ ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext fun l => h l.val l.isLt)
  have hnor : ν ⟨flagFirstIndex ν, hf⟩ ≠ 0 := flagFirstIndex_ne_zero_of_exists hex
  rcases lt_trichotomy (ν ⟨flagFirstIndex ν, hf⟩) 0 with hneg | heq | hgt
  · have hbefore : ∀ l, l < (⟨flagFirstIndex ν, hf⟩ : Fin m) → ν l = 0 := by
      intro l hl
      exact flagFirstIndex_zero_of_lt l.isLt hl
    have := exponentOfCoordinates_neg_of_leading hneg hbefore
    exact absurd this (not_lt.mpr hpos.le)
  · exact absurd heq hnor
  · exact hgt

/-- Small presentation arguments with real analytic ordinary factors have a small imaginary
part per unit height on the late rooms. -/
theorem presentation_small {E : FlagChartExtension D} (P : FlagPresentation E)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hball : Metric.ball (complexify b) (4 * ρ) ⊆ P.ordinaryDomain)
    (hreal : ∀ t x, x ∈ Metric.ball b E.radius → (P.factor t (complexify x)).im = 0)
    (r : Fin m) (W : PacketRequest m n k b)
    (hW : ∀ t (ht : flagFirstIndex (P.exponent t) < m),
      2 + 4 * ∑ l, |if l = ⟨flagFirstIndex (P.exponent t), ht⟩ then 0
        else P.exponent t l / P.exponent t ⟨flagFirstIndex (P.exponent t), ht⟩| ≤ W.minimumSideWeight)
    (M : ℝ) (p : ℕ) (εm : VanishingModulus) (δ : ℝ) (hδ : 0 < δ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W,
        ChartControlledTest (E.restrict ρ hρ) (E.restrict ρ hρ).domain M p εm T →
        ChartTestRooms (E.restrict ρ hρ) T →
        ∀ sign (j : Fin m) z, j ≤ r → z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re → ∀ t, ¬ P.Early j.val t →
            ‖P.argument t (T.input z)‖ ≤ δ ∧ |(P.argument t (T.input z)).im| ≤ δ * |z.im| := by
  classical
  let cb := Metric.closedBall (complexify b) (2 * ρ)
  have hcb : cb ⊆ P.ordinaryDomain :=
    (Metric.closedBall_subset_ball (by linarith : 2 * ρ < 4 * ρ)).trans hball
  choose B hB using fun t => (isCompact_closedBall (complexify b) (2 * ρ)).exists_bound_of_continuousOn
    ((P.factor_analytic t).continuousOn.mono hcb)
  choose L hL0 hL using fun t => lipschitz_on_closedBall hρ ((P.factor_analytic t).mono hball)
  let K : ℝ := 1 + ∑ t, |B t| + |M| * ∑ t, L t
  have hsumL : 0 ≤ ∑ t, L t := Finset.sum_nonneg fun t _ => hL0 t
  have hK : 0 < K := by dsimp [K]; positivity
  have hBK (t : Fin P.count) : B t ≤ K := by
    have hb := Finset.single_le_sum (f := fun t => |B t|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ t)
    have hh : 0 ≤ |M| * ∑ t, L t := mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun t _ => hL0 t)
    dsimp [K]
    linarith [le_abs_self (B t)]
  have hLK (t : Fin P.count) : L t * |M| ≤ K := by
    have hb := Finset.single_le_sum (f := L) (fun t _ => hL0 t) (Finset.mem_univ t)
    have hh := mul_le_mul_of_nonneg_left hb (abs_nonneg M)
    have hh' : 0 ≤ ∑ t, |B t| := Finset.sum_nonneg fun t _ => abs_nonneg _
    dsimp [K]
    nlinarith
  have hbound : ∀ w ∈ (E.restrict ρ hρ).domain, ∀ t, ‖P.factor t w‖ ≤ K := by
    intro w hw t
    exact (hB t w (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.ball_subset_closedBall (E.restrict_domain ρ hρ hw)))).trans (hBK t)
  obtain ⟨HN, hHN, hnorm⟩ := presentation_argument_small_box P
    (E.restrict ρ hρ).domain W K hbound hW M p εm hδ
  let f : Fin P.count → Fin m := fun t => ⟨flagFirstIndex (P.exponent t),
    flagFirstIndex_lt_of_pos (P.exponent_positive t)⟩
  have hpos (t : Fin P.count) : 0 < P.exponent t (f t) := flagFirstIndex_pos (P.exponent_positive t)
  have hlow (t : Fin P.count) (l : Fin m) (hl : l < f t) : P.exponent t l = 0 :=
    flagFirstIndex_zero_of_lt l.isLt hl
  choose HI hHI him using fun t => primary_im_small (D := D) (P.exponent t) (f t)
    (hpos t) (hlow t) M p εm K δ hK hδ
  let R : ℝ := max 1 (max M (2 * M ^ 2 / ρ))
  let H : RateThreshold m := ⟨HN.comparisons ++
    (List.finRange P.count).flatMap (fun t => (HI t).comparisons) ++ [(.logarithm r, M * R)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_singleton] at he
    rcases he with (he | ⟨t, he⟩) | rfl
    · exact hHN e he
    · exact hHI t e he
    · exact Or.inl ⟨r, rfl⟩
  intro T hT hCR sign j z hjr hz hready t hlate
  obtain ⟨hbox, hbg, -, -, -, -, -, hcM, hbp, hpp, herr, -, hdrift⟩ := hT
  have hCR' : ChartTestRooms E T := hCR
  have hnready : HN.Ready T.path z.re := by
    intro e he
    apply hready
    simp only [H, List.mem_append]
    exact Or.inl (Or.inl he)
  have hiready : (HI t).Ready T.path z.re := by
    intro e he
    apply hready
    simp only [H, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    exact Or.inl (Or.inr ⟨t, he⟩)
  refine ⟨hnorm T hCR' hbox hcM hbp hpp herr sign j z hz hnready t hlate, ?_⟩
  have hM0 : 0 < M := T.geometry.constant_positive.trans_le hcM
  have hR0 : 0 ≤ R := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hlog : M * R ≤ T.path.referenceLog r z.re := hready (.logarithm r, M * R) (by simp [H])
  have hrr : R ≤ T.path.rate r z.re := by
    apply le_trans ?_ (T.geometry.real_rate_bounds sign j r z.re hz.1).1
    rw [le_div_iff₀ T.geometry.constant_positive]
    nlinarith [mul_le_mul_of_nonneg_right hcM hR0]
  have hrj : T.path.rate r z.re ≤ T.path.rate j z.re := by
    rcases hjr.eq_or_lt with rfl | hjr
    · exact le_rfl
    · exact (T.geometry.real_rate_order sign j j r z.re hz.1 hjr).le
  have hrj0 : 0 < T.path.rate j z.re := T.geometry.rates_positive sign j z.re hz.1
  have hwidth : |z.im| * T.path.rate j z.re ≤ M := by
    exact ((le_div_iff₀ hrj0).mp (T.geometry.angular_width sign j z hz)).trans hcM
  have hRM : M ≤ T.path.rate j z.re :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hrr.trans hrj))
  have hheight : |z.im| ≤ 1 := by nlinarith [abs_nonneg z.im]
  have hRR : 2 * M ^ 2 / ρ ≤ T.path.rate j z.re :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (hrr.trans hrj))
  have hdist : M * |z.im| ≤ ρ / 2 := by
    have hh := (div_le_iff₀ hρ).mp hRR
    have hh' := mul_le_mul_of_nonneg_right hh (abs_nonneg z.im)
    have hw' := mul_le_mul_of_nonneg_right hwidth hρ.le
    have hprod : M * (2 * M * |z.im| - ρ) ≤ 0 := by nlinarith
    by_contra hnot
    have hp : 0 < 2 * M * |z.im| - ρ := by linarith
    have hm := mul_pos hM0 hp
    linarith
  let v : Space n := T.ordinary.real_reference z.re
  have hd : ‖T.ordinary.value z - complexify v‖ ≤ M * |z.im| := hdrift sign j z hz hheight
  have hw : T.ordinary.value z ∈ Metric.ball (complexify b) ρ := E.restrict_domain ρ hρ (hbox sign j z hz)
  have hv : complexify v ∈ Metric.ball (complexify b) (2 * ρ) := by
    rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
    have hh := norm_add_le (complexify v - T.ordinary.value z) (T.ordinary.value z - complexify b)
    have hrev : ‖complexify v - T.ordinary.value z‖ = ‖T.ordinary.value z - complexify v‖ :=
      norm_sub_rev _ _
    rw [sub_add_sub_cancel, hrev] at hh
    nlinarith
  have hfreal : (P.factor t (complexify v)).im = 0 := by
    apply real_on_ball (by linarith : 0 < 4 * ρ) E.radius_positive
      ((P.factor_analytic t).mono hball) (hreal t) v
    have hv' : complexify v ∈ Metric.ball (complexify b) (4 * ρ) :=
      (Metric.ball_subset_ball (by linarith)) hv
    simpa only [Metric.mem_ball, complexify_dist] using hv'
  have hfactor_im : |(P.factor t (T.ordinary.value z)).im| ≤ K * |z.im| := by
    have hh := (Complex.abs_im_le_norm (P.factor t (T.ordinary.value z) - P.factor t (complexify v))).trans
      (hL t _ (Metric.ball_subset_closedBall ((Metric.ball_subset_ball (by linarith)) hw))
        _ (Metric.ball_subset_closedBall hv))
    simp only [Complex.sub_im, hfreal, sub_zero] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left hd (hL0 t)).trans (by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      simpa only [abs_of_pos hM0] using hLK t))
  have hjf : j ≤ f t := by
    change ¬ flagFirstIndex (P.exponent t) < j.val at hlate
    exact Fin.le_def.mpr (not_lt.mp hlate)
  have harg : P.argument t (T.input z) = Complex.exp (-∑ l, (P.exponent t l : ℂ) *
      (T.geometry.determination sign j).scale l z) * P.factor t (T.ordinary.value z) := by
    unfold FlagPresentation.argument flagShiftFrom
    have hord : complexOrdinaryPart (T.input z) = T.ordinary.value z := by
      ext i
      simp [complexOrdinaryPart, PacketTest.input]
    rw [hord]
    congr 2
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro l _
    simp only [Nat.zero_le, ite_true]
    rw [flagScales_input_eq_scale E T hz (hbg sign j z hz) l]
  rw [harg]
  exact him t E T hCR' ((hW t _).trans T.side_weight_guard) hcM hbp hpp herr sign j z hjf hz hiready
    _ (hbound _ (hbox sign j z hz) t) hfactor_im

end Hilbert16.MixedLayers.RatioCorrections
