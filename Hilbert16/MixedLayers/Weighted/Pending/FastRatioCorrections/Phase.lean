import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Pending.FastRatioCorrections.Analytic
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.Pending.GapComparisons
noncomputable section

namespace Hilbert16.MixedLayers.RatioCorrections

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- A primary shift with a linearly controlled ordinary factor has arbitrarily small
imaginary part per unit height on ready rooms. -/
theorem primary_im_small (c : Space m) (f : Fin m) (hc : 0 < c f)
    (hbefore : ∀ l, l < f → c l = 0) (M : ℝ) (p : ℕ) (εm : VanishingModulus)
    (K δ : ℝ) (hK : 0 < K) (hδ : 0 < δ) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {W : PacketRequest m n k b} (E : FlagChartExtension D) (T : PacketTest F n b W),
        ChartTestRooms E T →
        2 + 4 * ∑ l, |if l = f then 0 else c l / c f| ≤ T.geometry.sideWeight →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ εm.value u) →
        ∀ sign (j : Fin m) z, j ≤ f → z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re → ∀ q : ℂ, ‖q‖ ≤ K → |q.im| ≤ K * |z.im| →
            |(Complex.exp (-∑ l, (c l : ℂ) *
              (T.geometry.determination sign j).scale l z) * q).im| ≤ δ * |z.im| := by
  obtain ⟨H₀, hH₀, hdom⟩ := chart_primary_dominance_of_start (C := D) c f hc hbefore M p εm
  obtain ⟨U, hU⟩ : ∃ U, ∀ u ≥ U, εm.value u ≤ 1 :=
    Filter.mem_atTop_sets.mp (εm.tends_zero (Iic_mem_nhds zero_lt_one))
  let S : ℝ := ∑ l, |c l|
  obtain ⟨R₁, hR₁⟩ := Filter.eventually_atTop.mp
    (eventually_polynomial_le_exp (2 * M * S) (p + 1))
  obtain ⟨R₂, hR₂⟩ := Filter.eventually_atTop.mp
    (eventually_decay_exp_le (c f / 2) (2 * K) δ (by linarith) (by positivity) hδ p 3 (by norm_num))
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le f.val) f.isLt
  let H : RateThreshold m := ⟨H₀.comparisons ++
    [(.logarithm f, max 1 (max R₁ R₂)), (.logarithm ⟨m - 1, by omega⟩, Real.exp U)] ++
      allGapComparisons m 0⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (he | rfl | rfl) | he
    · exact hH₀ e he
    · exact Or.inl ⟨f, rfl⟩
    · exact Or.inl ⟨_, rfl⟩
    · obtain ⟨a, l, hal, rfl⟩ := mem_allGapComparisons.mp he
      exact Or.inr ⟨a, l, hal, rfl⟩
  intro W E T hT hW hM hbp hpp herr sign j z hjf hz hready q hq hqi
  have hstart : T.path.start < z.re := by
    have hs := hz.1
    rw [T.geometry.common_start] at hs
    exact lt_of_le_of_lt T.geometry.path_start hs
  have hMpos : 0 < M := T.geometry.constant_positive.trans_le hM
  have hr₀ : H₀.Ready T.path z.re := by
    intro e he
    exact hready e (by simp only [H, List.mem_append]; exact Or.inl (Or.inl he))
  have hL : max 1 (max R₁ R₂) ≤ T.path.referenceLog f z.re :=
    hready (.logarithm f, max 1 (max R₁ R₂)) (by simp [H])
  have he : T.geometry.error.value z.re ≤ 1 := by
    have hh := hready (.logarithm ⟨m - 1, by omega⟩, Real.exp U) (by simp [H])
    have hlast : (⟨m - 1, by omega⟩ : Fin m) = T.path.smallestNode := by
      apply Fin.ext
      have := T.path.smallest_last
      simp only [Fin.val_mk]
      omega
    change Real.exp U ≤ T.path.referenceLog ⟨m - 1, by omega⟩ z.re at hh
    rw [hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at hh
    exact (herr z.re (by rw [← T.geometry.common_start sign j]; exact hz.1.le)).trans (hU _ hh)
  let L := T.path.referenceLog f z.re
  let Z := (T.geometry.determination sign j).scale
  let w : ℂ := -∑ l, (c l : ℂ) * Z l z
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hR1 : R₁ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hR2 : R₂ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hratef : 0 < T.path.rate f z.re := by
    exact T.geometry.rates_positive sign f z.re (by simpa only [T.geometry.common_start]
      using (show T.geometry.commonStart < z.re from by simpa only [T.geometry.common_start] using hz.1))
  have hrate_bound : T.path.rate f z.re ≤ M * (1 + L) ^ (p + 1) := by
    have hb := (T.geometry.real_rate_bounds sign j f z.re hz.1).2
    have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hlogle : 1 + Real.log L ≤ 1 + L := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < L)]
    have hp : (1 + Real.log L) ^ T.geometry.polylogPower ≤ (1 + L) ^ p :=
      (pow_le_pow_left₀ (by linarith) hlogle _).trans
        (pow_le_pow_right₀ (by linarith) hpp)
    calc
      T.path.rate f z.re ≤ T.geometry.constant * L * (1 + Real.log L) ^ T.geometry.polylogPower := hb
      _ ≤ M * (1 + L) * (1 + L) ^ p := by gcongr <;> linarith
      _ = M * (1 + L) ^ (p + 1) := by rw [pow_succ]; ring
  have hscale (l : Fin m) (hfl : f ≤ l) :
      |(Z l z).im| ≤ Real.exp (L + 1) * (2 * |z.im| * T.path.rate f z.re) := by
    have hjl := hjf.trans hfl
    have hphase := T.geometry.angular_imaginary sign j l z hjl hz
    have hreal := T.geometry.angular_real sign j l z hjl hz
    have horder : T.path.referenceLog l z.re ≤ L := by
      rcases hfl.eq_or_lt with rfl | hfl
      · exact le_rfl
      · have hh := hready (gapExpression f l, 0) (by
          simp only [H, List.mem_append]
          exact Or.inr (mem_allGapComparisons.mpr ⟨f, l, hfl, rfl⟩))
        change 0 ≤ T.path.referenceLog f z.re + -1 * T.path.referenceLog l z.re at hh
        dsimp [L]
        linarith
    have hratel : T.path.rate l z.re ≤ T.path.rate f z.re := by
      rcases hfl.eq_or_lt with rfl | hfl
      · exact le_rfl
      · exact (T.geometry.real_rate_order sign j f l z.re hz.1 hfl).le
    have hratel0 : 0 ≤ T.path.rate l z.re := by
      have hb := (T.geometry.real_rate_bounds sign j l z.re hz.1).1
      have hl := T.geometry.reference_positive sign j l z.re hz.1
      exact (div_nonneg (by linarith) T.geometry.constant_positive.le).trans hb
    have him : |((T.geometry.determination sign j).logarithm l z).im| ≤
        2 * |z.im| * T.path.rate f z.re := by
      have ht : |z.im * T.path.rate l z.re| = |z.im| * T.path.rate l z.re := by
        rw [abs_mul, abs_of_nonneg hratel0]
      have ha := abs_add_le
        (((T.geometry.determination sign j).logarithm l z).im - z.im * T.path.rate l z.re)
        (z.im * T.path.rate l z.re)
      rw [sub_add_cancel, ht] at ha
      have hpos : 0 ≤ |z.im| * T.path.rate l z.re := mul_nonneg (abs_nonneg _) hratel0
      nlinarith [mul_le_mul_of_nonneg_right he hpos,
        mul_le_mul_of_nonneg_left hratel (abs_nonneg z.im)]
    calc
      |(Z l z).im| ≤ Real.exp (((T.geometry.determination sign j).logarithm l z).re) *
          |((T.geometry.determination sign j).logarithm l z).im| := abs_im_exp_le _
      _ ≤ Real.exp (L + 1) * (2 * |z.im| * T.path.rate f z.re) := by
        apply mul_le_mul _ him (abs_nonneg _) (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        have hh := (abs_le.mp hreal).2
        linarith
  have hwi : |w.im| ≤ Real.exp (3 * L) * |z.im| := by
    have hsum : |w.im| ≤ ∑ l, |c l| * |(Z l z).im| := by
      dsimp [w]
      simp only [Complex.neg_im, abs_neg, Complex.im_sum, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp only [abs_mul]; exact le_rfl)
    have hbound : (∑ l, |c l| * |(Z l z).im|) ≤
        2 * M * S * (1 + L) ^ (p + 1) * Real.exp (L + 1) * |z.im| := by
      calc
        (∑ l, |c l| * |(Z l z).im|) ≤
            ∑ l, |c l| * (Real.exp (L + 1) * (2 * |z.im| * T.path.rate f z.re)) := by
          apply Finset.sum_le_sum
          intro l _
          by_cases hfl : f ≤ l
          · exact mul_le_mul_of_nonneg_left (hscale l hfl) (abs_nonneg _)
          · simp [hbefore l (lt_of_not_ge hfl)]
        _ = 2 * S * T.path.rate f z.re * Real.exp (L + 1) * |z.im| := by
          rw [← Finset.sum_mul]
          dsimp [S]
          ring
        _ ≤ 2 * S * (M * (1 + L) ^ (p + 1)) * Real.exp (L + 1) * |z.im| := by
          gcongr
        _ = _ := by ring
    calc
      |w.im| ≤ 2 * M * S * (1 + L) ^ (p + 1) * Real.exp (L + 1) * |z.im| := hsum.trans hbound
      _ ≤ Real.exp L * Real.exp (L + 1) * |z.im| := by
        gcongr
        exact hR₁ L hR1
      _ ≤ Real.exp (3 * L) * |z.im| := by
        rw [← Real.exp_add]
        gcongr
        linarith
  have hdecay : Real.exp w.re ≤ Real.exp (-(c f / 2 * (Real.exp L / (1 + L) ^ p))) := by
    have hb := T.geometry.retained_buffer sign j f z hjf hz
    have hpow : (1 + L) ^ T.geometry.bufferPower ≤ (1 + L) ^ p :=
      pow_le_pow_right₀ (by linarith) hbp
    have hbuf : Real.exp L / (1 + L) ^ p ≤ (Z f z).re :=
      (div_le_div_of_nonneg_left (Real.exp_pos L).le (pow_pos (by linarith) _) hpow).trans hb
    have hd := hdom E T hT hW hM hbp hpp herr sign j z hjf hz hr₀
    apply Real.exp_le_exp.mpr
    dsimp [w]
    nlinarith [mul_le_mul_of_nonneg_left hbuf (by linarith : 0 ≤ c f / 2)]
  have hexp1 : 1 ≤ Real.exp (3 * L) := Real.one_le_exp (by linarith)
  calc
    |(Complex.exp w * q).im| ≤ Real.exp w.re * K * (Real.exp (3 * L) + 1) * |z.im| :=
      abs_im_exp_mul_le w q |z.im| K (Real.exp (3 * L)) (abs_nonneg _) hK.le hq hqi hwi
    _ ≤ Real.exp (-(c f / 2 * (Real.exp L / (1 + L) ^ p))) *
        K * (2 * Real.exp (3 * L)) * |z.im| := by
      gcongr
      nlinarith
    _ = Real.exp (-(c f / 2 * (Real.exp L / (1 + L) ^ p))) *
        (2 * K) * Real.exp (3 * L) * |z.im| := by ring
    _ ≤ δ * |z.im| := mul_le_mul_of_nonneg_right (hR₂ L hR2) (abs_nonneg _)

end Hilbert16.MixedLayers.RatioCorrections
