import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.Pending.BelowGoodLaterRatio
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LeadBandBelowSide
import Hilbert16.Separation.GoodPhase
/-!
# Later real parts are small below the sides of the non-root bands
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- On the part of the rooms of the non-root bands below their sides, every later real part is small against a retained one, for tests carrying the chart backgrounds, at thresholds in the logarithms, their gaps and the error modulus only. -/
theorem chart_ratio_dominance_belowSide (i : Fin m) (K : ℝ) (hK : 0 ≤ K) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension C) (T : PacketTest F n b R),
        (∀ sign j z, z ∈ (T.geometry.room sign j).domain → ∀ l,
          (T.geometry.determination sign j).background z l = E.background (T.ordinary.value z) l) →
        K ≤ T.geometry.sideWeight → (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ i → 0 < j.val → z ∈ (T.geometry.room sign j).belowSide →
          H.Ready T.path z.re → ∀ l, i < l →
            K * (flagScales E (T.input z) l).re ≤ (flagScales E (T.input z) i).re := by
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  set e₀ : ℝ := 1 / (10 * (K + 1)) with he₀
  have he₀pos : 0 < e₀ := by positivity
  have he₀le : e₀ ≤ 1 / 10 := by
    rw [he₀]; gcongr; linarith
  obtain ⟨U, hU⟩ : ∃ U, ∀ u ≥ U, ε.value u ≤ e₀ :=
    Filter.mem_atTop_sets.mp (ε.tends_zero (Iic_mem_nhds he₀pos))
  set g₀ : ℝ := Real.log (4 * (K + 1)) with hg₀
  have hg₀nn : 0 ≤ g₀ := Real.log_nonneg (by linarith)
  have hexpg₀ : Real.exp (-g₀) = 1 / (4 * (K + 1)) := by
    rw [Real.exp_neg, hg₀, Real.exp_log (by positivity), one_div]
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m :=
    ⟨(.logarithm i, 8 * (1 + K)) :: (.logarithm last, Real.exp U) :: allGapComparisons m g₀⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp only [H, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
    · obtain ⟨a, b', hab, rfl⟩ := mem_allGapComparisons.mp he
      exact Or.inr ⟨a, b', hab, rfl⟩
  intro R E T hbgT hKw herr sign j z hji hj0 hz hr l hil
  have hdom : z ∈ (T.geometry.room sign j).domain := hz.1
  have hside : signedHeight sign z ≤ (T.geometry.room sign j).side z.re := hz.2
  -- Readiness at a point of any room.
  have facts : ∀ (j : Fin m) z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re →
      8 * (1 + K) ≤ T.path.referenceLog i z.re ∧ T.geometry.error.value z.re ≤ e₀ ∧
        ∀ a b' : Fin m, a < b' →
          Real.exp (-(T.path.referenceLog a z.re - T.path.referenceLog b' z.re)) ≤
            1 / (4 * (K + 1)) := by
    intro j z hz hr
    have hstart : T.path.start < z.re := by
      have h1 := hz.1
      rw [T.geometry.common_start] at h1
      exact lt_of_le_of_lt T.geometry.path_start h1
    refine ⟨hr (.logarithm i, 8 * (1 + K)) (by simp [H]), ?_, ?_⟩
    · have hlast : T.path.smallestNode = last := by
        apply Fin.ext
        have := T.path.smallest_last
        simp only [last]; omega
      have h2 := hr (.logarithm last, Real.exp U) (by simp [H])
      change Real.exp U ≤ T.path.referenceLog last z.re at h2
      rw [← hlast, T.path.smallest_log z.re hstart, Real.exp_le_exp] at h2
      exact (herr z.re).trans (hU z.re h2)
    · intro a b' hab
      have h3 := hr (gapExpression a b', g₀)
        (by simp only [H, List.mem_cons]; exact Or.inr (Or.inr
          (mem_allGapComparisons.mpr ⟨a, b', hab, rfl⟩)))
      change g₀ ≤ T.path.referenceLog a z.re + -1 * T.path.referenceLog b' z.re at h3
      rw [← hexpg₀, Real.exp_le_exp]
      linarith
  have retained_pos : ∀ (j x : Fin m) z, j ≤ x → z ∈ (T.geometry.room sign j).domain →
      0 < ((T.geometry.determination sign j).scale x z).re := by
    intro j x z hjx hz
    refine lt_of_lt_of_le ?_ (T.geometry.retained_buffer sign j x z hjx hz)
    have hL := T.geometry.reference_positive sign j x z.re hz.1
    exact div_pos (by simp only [FreePath.scale]; exact Real.exp_pos _)
      (pow_pos (by linarith) _)
  rcases hji.lt_or_eq with hlt | hjeq
  · have hbg := hbgT sign j z hdom
    obtain ⟨hLi, he, hgap⟩ := facts j z hdom hr
    rw [flagScales_input_eq_scale E T hdom hbg l, flagScales_input_eq_scale E T hdom hbg i]
    have hpi := retained_pos j i z hji hdom
    set Zi := ((T.geometry.determination sign j).scale i z).re
    set Zl := ((T.geometry.determination sign j).scale l z).re
    have hKe : K * e₀ ≤ 1 / 10 := by
      rw [he₀, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hKq : K * (1 / (4 * (K + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hpos := Hilbert16.Separation.signedHeight_positive_of_nonroot T.geometry hj0 hdom
    by_cases hf : (T.geometry.room sign j).good z.re -
        (T.geometry.room sign j).collarWidth z.re < signedHeight sign z
    · have hlr := T.geometry.later_ratio sign j i l z hlt hil ⟨hdom, hf, hside⟩
      have hKe' : K * T.geometry.error.value z.re ≤ 1 :=
        (mul_le_mul_of_nonneg_left he hK).trans (hKe.trans (by norm_num))
      calc K * Zl ≤ K * (T.geometry.error.value z.re * Zi) :=
            mul_le_mul_of_nonneg_left hlr hK
        _ = (K * T.geometry.error.value z.re) * Zi := by ring
        _ ≤ 1 * Zi := mul_le_mul_of_nonneg_right hKe' hpi.le
        _ = Zi := one_mul _
    · push Not at hf
      have hc := (T.geometry.room sign j).collar_positive z.re hdom.1
      have hb := belowGood_later_ratio T.geometry hlt hil hdom hpos.le (by linarith)
        (he.trans he₀le)
      have hx := hgap i l hil
      have hcoef : K * (2 * Real.exp (-(T.path.referenceLog i z.re -
          T.path.referenceLog l z.re)) + 2 * T.geometry.error.value z.re) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hx hK
        have h2 := mul_le_mul_of_nonneg_left he hK
        nlinarith
      calc K * Zl ≤ K * ((2 * Real.exp (-(T.path.referenceLog i z.re -
            T.path.referenceLog l z.re)) + 2 * T.geometry.error.value z.re) * Zi) :=
            mul_le_mul_of_nonneg_left hb hK
        _ = (K * (2 * Real.exp (-(T.path.referenceLog i z.re -
            T.path.referenceLog l z.re)) + 2 * T.geometry.error.value z.re)) * Zi := by
            ring
        _ ≤ 1 * Zi := mul_le_mul_of_nonneg_right hcoef hpi.le
        _ = Zi := one_mul _
  · subst hjeq
    have hbg := hbgT sign j z hdom
    rw [flagScales_input_eq_scale E T hdom hbg l, flagScales_input_eq_scale E T hdom hbg j]
    exact leadBand_ratio_belowSide T.geometry hil hdom hside hK hKw

end Hilbert16.OneRateLayers
