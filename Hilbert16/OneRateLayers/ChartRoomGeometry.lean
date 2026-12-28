import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartDispersal
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.Pending.BelowGoodLaterRatio
import Hilbert16.OneRateLayers.Pending.ChartPrimaryAlgebra
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.GapComparisons
import Hilbert16.OneRateLayers.Pending.LeadBandAboveSide
import Hilbert16.OneRateLayers.Pending.LeadBandBelowSide
import Hilbert16.OneRateLayers.Pending.NearRayLaterRatio
import Hilbert16.OneRateLayers.Pending.NextRoomAboveSide
import Hilbert16.Separation.GoodPhase
/-!
# Side dominance of a primary combination on chart rooms

On the band rooms of a test whose rooms end within twice the minimal side
width above their sides, a primary combination `∑ c_l Z_l` with positive
leading coefficient at a node `i` keeps half of the real part of its leading
term on every band up to `i`, once the side weight is large against the
ratios `c_l / c_i`.

The later real parts `Re Z_l`, `l > i`, are small against `Re Z_i` on every
room `j ≤ i`: below the side of band `i` by its inward buffer; in the short
room above that side because the buffer pays the vertical variation of the
scales; on the fringe of an earlier band by the later ratio; below the good
contour of an earlier band because the cosine ratio of the two phases only
grows with the height, up to the angular error, so the fringe ratio
propagates down; near the real ray because all retained cosines are bounded
below; and above the side of an earlier band the point lies in the next band
room, where the same scales are compared.

Source: `02-flags.tex:581–727`; `03-separation.tex:114–147`;
`07-regular.tex:449–455`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- Every later real part is small against a retained one on the far rooms of
every band up to it, for chart-room tests whose side weight is at least the
prescribed weight. Source: `02-flags.tex:581–727` (Lemma flags-contours,
Equations flags-later-real and flags-buffer, and the cosine comparison
flags-cosine); `03-separation.tex:114–147`. -/
theorem chart_ratio_dominance (i : Fin m) (K : ℝ) (hK : 0 ≤ K) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension C) (T : PacketTest F n b R),
        ChartTestRooms E T → K ≤ T.geometry.sideWeight →
        (∀ u, T.geometry.commonStart < u → T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ i → z ∈ (T.geometry.room sign j).domain →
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
  intro R E T hT hKw herr sign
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
      exact (herr z.re (by have h1 := hz.1; rwa [T.geometry.common_start] at h1)).trans
        (hU z.re h2)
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
  have main : ∀ d : ℕ, ∀ (j : Fin m), i.val - j.val = d → j ≤ i →
      ∀ z, z ∈ (T.geometry.room sign j).domain → H.Ready T.path z.re → ∀ l, i < l →
        K * (flagScales E (T.input z) l).re ≤ (flagScales E (T.input z) i).re := by
    intro d
    induction d with
    | zero =>
      intro j hd hji z hz hr l hil
      have hji' : j = i := Fin.ext (by have := Fin.le_def.mp hji; omega)
      subst hji'
      obtain ⟨hLi, he, hgap⟩ := facts j z hz hr
      have hbg := hT.1 sign j z hz
      rw [flagScales_input_eq_scale E T hz hbg l, flagScales_input_eq_scale E T hz hbg j]
      by_cases hs : signedHeight sign z ≤ (T.geometry.room sign j).side z.re
      · exact leadBand_ratio_belowSide T.geometry hil hz hs hK hKw
      · push Not at hs
        obtain ⟨hup, hsw⟩ := hT.2.1 sign j z.re hz.1
        have hgl : T.path.referenceLog l z.re ≤ T.path.referenceLog j z.re := by
          have h1 := hgap j l hil
          have h2 : 1 / (4 * (K + 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have h3 := h1.trans h2
          rw [← Real.exp_zero, Real.exp_le_exp] at h3
          linarith
        exact leadBand_ratio_aboveSide T.geometry hil hz hs hup hsw hT.2.2.1 hK hKw
          (he.trans he₀le) hgl hLi
    | succ d ih =>
      intro j hd hji z hz hr l hil
      have hji' : j < i := Fin.lt_def.mpr (by have := Fin.le_def.mp hji; omega)
      have hj1 : j.val + 1 < m := by have := i.isLt; have := Fin.lt_def.mp hji'; omega
      obtain ⟨hLi, he, hgap⟩ := facts j z hz hr
      by_cases hs : (T.geometry.room sign j).side z.re < signedHeight sign z
      · obtain ⟨hup, hsw⟩ := hT.2.1 sign j z.re hz.1
        have hgl : T.path.referenceLog ⟨j.val + 1, hj1⟩ z.re ≤ T.path.referenceLog j z.re := by
          have h1 := hgap j ⟨j.val + 1, hj1⟩ (Fin.lt_def.mpr (by simp))
          have h2 : 1 / (4 * (K + 1)) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          have h3 := h1.trans h2
          rw [← Real.exp_zero, Real.exp_le_exp] at h3
          linarith
        have hz' := mem_nextRoom_of_aboveSide T.geometry hj1 hz hs hup hsw hgl
        exact ih ⟨j.val + 1, hj1⟩ (by simp only; omega)
          (Fin.le_def.mpr (by have := Fin.lt_def.mp hji'; simp only; omega)) z hz' hr l hil
      · push Not at hs
        have hbg := hT.1 sign j z hz
        rw [flagScales_input_eq_scale E T hz hbg l, flagScales_input_eq_scale E T hz hbg i]
        have hpi := retained_pos j i z hji hz
        set Zi := ((T.geometry.determination sign j).scale i z).re
        set Zl := ((T.geometry.determination sign j).scale l z).re
        have hge : 0 ≤ T.geometry.error.value z.re := T.geometry.error.nonnegative _
        have hKe : K * e₀ ≤ 1 / 10 := by
          rw [he₀, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        have hKq : K * (1 / (4 * (K + 1))) ≤ 1 / 4 := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        by_cases hf : (T.geometry.room sign j).good z.re -
            (T.geometry.room sign j).collarWidth z.re < signedHeight sign z
        · have hlr := T.geometry.later_ratio sign j i l z hji' hil ⟨hz, hf, hs⟩
          have hKe' : K * T.geometry.error.value z.re ≤ 1 :=
            (mul_le_mul_of_nonneg_left he hK).trans (hKe.trans (by norm_num))
          calc K * Zl ≤ K * (T.geometry.error.value z.re * Zi) :=
                mul_le_mul_of_nonneg_left hlr hK
            _ = (K * T.geometry.error.value z.re) * Zi := by ring
            _ ≤ 1 * Zi := mul_le_mul_of_nonneg_right hKe' hpi.le
            _ = Zi := one_mul _
        · push Not at hf
          by_cases h0 : 0 ≤ signedHeight sign z
          · have hc := (T.geometry.room sign j).collar_positive z.re hz.1
            have hb := belowGood_later_ratio T.geometry hji' hil hz h0 (by linarith)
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
          · push Not at h0
            have hj0 : j.val = 0 := by
              by_contra hne
              exact absurd (Hilbert16.Separation.signedHeight_positive_of_nonroot T.geometry
                (Nat.pos_of_ne_zero hne) hz) (not_lt.mpr h0.le)
            have hlow := hT.2.2.2 sign j hj0 z.re hz.1
            have hrate := T.geometry.rates_positive sign j z.re hz.1
            have habs : |z.im| = -signedHeight sign z := by
              have h1 : |z.im| = |signedHeight sign z| := by
                cases sign <;> simp [signedHeight, lateralSign]
              rw [h1, abs_of_neg h0]
            have hv : |z.im| * T.path.rate j z.re ≤ 1 := by
              have h1 : -signedHeight sign z ≤ 1 / T.path.rate j z.re := by
                linarith [hz.2.1]
              rw [habs]
              calc -signedHeight sign z * T.path.rate j z.re
                  ≤ 1 / T.path.rate j z.re * T.path.rate j z.re :=
                    mul_le_mul_of_nonneg_right h1 hrate.le
                _ = 1 := by field_simp
            obtain ⟨-, hnr⟩ := nearRay_later_ratio T.geometry hji hil hz hv (he.trans he₀le)
            have hx := hgap i l hil
            have hcoef : K * (4 * Real.exp (-(T.path.referenceLog i z.re -
                T.path.referenceLog l z.re))) ≤ 1 := by
              have h1 := mul_le_mul_of_nonneg_left hx hK
              nlinarith
            calc K * Zl ≤ K * (4 * Real.exp (-(T.path.referenceLog i z.re -
                  T.path.referenceLog l z.re)) * Zi) :=
                mul_le_mul_of_nonneg_left hnr hK
              _ = (K * (4 * Real.exp (-(T.path.referenceLog i z.re -
                  T.path.referenceLog l z.re)))) * Zi := by ring
              _ ≤ 1 * Zi := mul_le_mul_of_nonneg_right hcoef hpi.le
              _ = Zi := one_mul _
  intro j z hji hz hr l hil
  exact main (i.val - j.val) j rfl hji z hz hr l hil

/-- Half of the leading real part of a primary combination survives on the
far rooms of every band up to its leading node, for chart-room tests at common
controls with a side weight large against the coefficient ratios.
Source: `02-flags.tex:581–727`; `03-separation.tex:114–147`;
`07-regular.tex:449–455`. -/
theorem chart_primary_dominance_of_start (c : Space m) (i : Fin m) (hci : 0 < c i)
    (hlow : ∀ l, l < i → c l = 0) (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension C) (T : PacketTest F n b R),
        ChartTestRooms E T →
        2 + 4 * ∑ l, |if l = i then 0 else c l / c i| ≤ T.geometry.sideWeight →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.commonStart ≤ u → T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ i → z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re →
          c i / 2 * ((T.geometry.determination sign j).scale i z).re ≤
            (∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z).re := by
  set S := ∑ l, |if l = i then 0 else c l / c i| with hSdef
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨H, hH, hkey⟩ := chart_ratio_dominance (n := n) (b := b) (C := C) i (2 * S)
    (by positivity) ε
  refine ⟨H, hH, ?_⟩
  intro R E T hT hw _ _ _ herr sign j z hji hz hr
  have hbg := hT.1 sign j z hz
  have hpos : ∀ x : Fin m, j ≤ x → 0 < ((T.geometry.determination sign j).scale x z).re := by
    intro x hjx
    refine lt_of_lt_of_le ?_ (T.geometry.retained_buffer sign j x z hjx hz)
    have hL := T.geometry.reference_positive sign j x z.re hz.1
    exact div_pos (by simp only [FreePath.scale]; exact Real.exp_pos _)
      (pow_pos (by linarith) _)
  apply primary_dominance_of_ratio c i hci hlow
  · exact (hpos i hji).le
  · intro l hil
    have h1 := hkey E T hT (by linarith) (fun u hu => herr u hu.le) sign j z hji hz hr l hil
    rw [flagScales_input_eq_scale E T hz hbg, flagScales_input_eq_scale E T hz hbg] at h1
    rw [abs_of_pos (hpos l (hji.trans hil.le))]
    exact h1

/-- The same dominance with the error bounded at every point. -/
theorem chart_primary_dominance (c : Space m) (i : Fin m) (hci : 0 < c i)
    (hlow : ∀ l, l < i → c l = 0) (M : ℝ) (p : ℕ) (ε : VanishingModulus) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ {R : PacketRequest m n k b} (E : FlagChartExtension C) (T : PacketTest F n b R),
        ChartTestRooms E T →
        2 + 4 * ∑ l, |if l = i then 0 else c l / c i| ≤ T.geometry.sideWeight →
        T.geometry.constant ≤ M → T.geometry.bufferPower ≤ p → T.geometry.polylogPower ≤ p →
        (∀ u, T.geometry.error.value u ≤ ε.value u) →
        ∀ sign (j : Fin m) z, j ≤ i → z ∈ (T.geometry.room sign j).domain →
          H.Ready T.path z.re →
          c i / 2 * ((T.geometry.determination sign j).scale i z).re ≤
            (∑ l, (c l : ℂ) * (T.geometry.determination sign j).scale l z).re := by
  obtain ⟨H, hH, hdom⟩ := chart_primary_dominance_of_start (C := C) (n := n) (b := b)
    c i hci hlow M p ε
  exact ⟨H, hH, fun E T hT hw hM hb hp herr =>
    hdom E T hT hw hM hb hp (fun u _ => herr u)⟩

end Hilbert16.OneRateLayers
