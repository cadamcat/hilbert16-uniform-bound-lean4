import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.ChartRoomGeometry
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.ScalarBounds
/-! # The inverse-index endpoint of a leading-modulus comparison -/

noncomputable section

namespace Hilbert16.OneRateLayers.PrefixLeadModulus

open Set Filter Hilbert16.Blueprint

/-- Side dominance leaves a positive fraction of a row's first real term.
The weight includes every absolute coefficient, so the remaining fraction
does not require doubling the side weight. -/
theorem row_lower_of_ratio {m : ℕ} (c : Space m) (s : Fin m)
    (ha : 0 < c s) (hzero : ∀ l, l < s → c l = 0) (Z : Fin m → ℂ)
    (hpos : ∀ l, s ≤ l → 0 ≤ (Z l).re)
    (hratio : ∀ l, s < l →
      (1 + (∑ t, |c t|) / c s) * (Z l).re ≤ (Z s).re) :
    c s / (1 + (∑ t, |c t|) / c s) * (Z s).re ≤
      (∑ l, (c l : ℂ) * Z l).re := by
  classical
  let S := ∑ t, |c t|
  let W := 1 + S / c s
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hW : 0 < W := by dsimp [W]; positivity
  have hWs : W * c s = c s + S := by dsimp [W]; field_simp
  have hx := hpos s le_rfl
  have hterm : ∀ l ∈ Finset.univ.erase s,
      -|c l| * (Z s).re ≤ W * (c l * (Z l).re) := by
    intro l hl
    have hne : l ≠ s := Finset.ne_of_mem_erase hl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hzero l hlt]
    · have hy := hpos l hgt.le
      have h1 : -(|c l| * (Z l).re) ≤ c l * (Z l).re := by
        have h2 := neg_abs_le (c l * (Z l).re)
        simpa [abs_mul, abs_of_nonneg hy] using h2
      have h2 := mul_le_mul_of_nonneg_left h1 hW.le
      have h3 := mul_le_mul_of_nonneg_left (hratio l hgt) (abs_nonneg (c l))
      change -|c l| * (Z s).re ≤ W * (c l * (Z l).re)
      dsimp only [W, S] at h2 ⊢
      nlinarith
  have hsum := Finset.sum_le_sum hterm
  have htail : ∑ l ∈ Finset.univ.erase s, |c l| ≤ S := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun _ _ _ => abs_nonneg _)
  have hlower : -S * (Z s).re ≤
      W * ∑ l ∈ Finset.univ.erase s, c l * (Z l).re := by
    calc -S * (Z s).re ≤ -(∑ l ∈ Finset.univ.erase s, |c l|) * (Z s).re := by
          nlinarith
      _ = ∑ l ∈ Finset.univ.erase s, -|c l| * (Z s).re := by
          simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      _ ≤ ∑ l ∈ Finset.univ.erase s, W * (c l * (Z l).re) := hsum
      _ = W * ∑ l ∈ Finset.univ.erase s, c l * (Z l).re := by rw [Finset.mul_sum]
  have hre : (∑ l, (c l : ℂ) * Z l).re =
      c s * (Z s).re + ∑ l ∈ Finset.univ.erase s, c l * (Z l).re := by
    rw [Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact (Finset.add_sum_erase _ _ (Finset.mem_univ s)).symm
  rw [hre]
  change c s / W * (Z s).re ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ hW]
  have hWsx := congrArg (fun y : ℝ => y * (Z s).re) hWs
  nlinarith

theorem exp_div_one_add_pow_large (p : ℕ) (M : ℝ) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      M ≤ Real.exp L / (1 + L) ^ p := by
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((tendsto_atTop.1 (Real.tendsto_exp_div_pow_atTop p)) (M * Real.exp 1))
  refine ⟨max 1 (U - 1), le_max_left _ _, ?_⟩
  intro L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have h1 := hU (1 + L) (by have := (le_max_right 1 (U - 1)).trans hL; linarith)
  rw [Real.exp_add] at h1
  have hd : 0 < (1 + L) ^ p := by positivity
  have h2 := (le_div_iff₀ hd).mp h1
  apply (le_div_iff₀ hd).mpr
  nlinarith [Real.exp_pos (1 : ℝ)]

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

/-- On the room of the first child itself, a dependent leading scale absorbs
every fixed multiple of that room's real scale. The background bound is on
the actual chart values in the rooms. -/
theorem endpoint_small (E : FlagChartExtension C) (T : ControlledPacketTests F b R ι)
    (hrooms : ∀ t, ChartTestRooms E (T.test t))
    (r s : Fin m) (hr : r ∉ Set.range F.freeNode)
    (ha : 0 < F.coefficient r s) (hzero : ∀ l, l < s → F.coefficient r l = 0)
    (B : ℝ) (hB : ∀ t sign z, z ∈ ((T.test t).geometry.room sign s).domain →
      ‖((T.test t).geometry.determination sign s).background z r‖ ≤ B)
    (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun _K H => ∀ t (sign : Bool) (z : ℂ),
      z ∈ ((T.test t).geometry.room sign s).domain → H.Ready (T.test t).path z.re →
      (((T.test t).geometry.determination sign s).scale s z).re ≤
        δ * ‖flagScales E ((T.test t).input z) r‖ := by
  let a := F.coefficient r s
  let W := 1 + (∑ l, |F.coefficient r l|) / a
  have hW : 0 < W := by
    have : 0 ≤ ∑ l, |F.coefficient r l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [W, a]; positivity
  have hκ : 0 < a / W := div_pos ha hW
  obtain ⟨M, hM, hsmall⟩ := endpoint_exp_absorbs (a / W) B δ hκ hδ
  obtain ⟨L₀, hL₀, hlarge⟩ := exp_div_one_add_pow_large T.bufferBound M
  obtain ⟨Hratio, hHratio, hratio⟩ := chart_ratio_dominance (C := C) s W hW.le T.geometry_error
  let H₀ : RateThreshold m := ⟨(.logarithm s, L₀) :: Hratio.comparisons⟩
  refine ⟨0, H₀, ?_, ?_⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · obtain ⟨t, ht, heq⟩ := T.logarithm_comparisons s
      exact ⟨t, ht, heq.symm⟩
    · rcases hHratio e he with ⟨j, hj⟩ | ⟨i, j, hij, heq⟩
      · obtain ⟨t, ht, hteq⟩ := T.logarithm_comparisons j
        exact ⟨t, ht, hj.trans hteq.symm⟩
      · obtain ⟨t, ht, hteq⟩ := T.gap_comparisons i j hij
        exact ⟨t, ht, heq.trans hteq.symm⟩
  intro K H _ hH t sign z hz hready
  let G := (T.test t).geometry
  let P := (T.test t).path
  let Z := fun l => (G.determination sign s).scale l z
  have hbg := (hrooms t).1 sign s z hz
  have hpos : ∀ l, s ≤ l → 0 ≤ (Z l).re := by
    intro l hsl
    have hL := G.reference_positive sign s l z.re hz.1
    exact (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)).le.trans
      (G.retained_buffer sign s l z hsl hz)
  have hweight : W ≤ G.sideWeight := by
    have h := G.dependency_dominance r s ha hzero
    dsimp [W, a]
    linarith
  have hratioReady : Hratio.Ready P z.re := by
    intro e he
    exact hready e (hH e (List.mem_cons_of_mem _ he))
  have hrat : ∀ l, s < l → W * (Z l).re ≤ (Z s).re := by
    intro l hsl
    have h := hratio E (T.test t) (hrooms t) hweight
      (fun u hu => T.geometry_error_bound t u ((T.test t).cut_lt_of_commonStart_lt hu).le)
      sign s z le_rfl hz hratioReady l hsl
    rwa [flagScales_input_eq_scale E (T.test t) hz hbg,
      flagScales_input_eq_scale E (T.test t) hz hbg] at h
  have hrow := row_lower_of_ratio (F.coefficient r) s ha hzero Z hpos hrat
  have hlog : a / W * (Z s).re - B ≤ ((G.determination sign s).logarithm r z).re := by
    rw [(G.determination sign s).dependency_identity z (G.domain_inside sign s hz) r hr,
      Complex.add_re]
    have hb : -B ≤ ((G.determination sign s).background z r).re :=
      (abs_le.mp ((Complex.abs_re_le_norm _).trans (hB t sign z hz))).1
    change a / W * (Z s).re - B ≤ _
    dsimp only [a, W, Z, BandDetermination.scale] at hrow ⊢
    linarith
  have hL : L₀ ≤ P.referenceLog s z.re :=
    hready (.logarithm s, L₀) (hH _ (List.mem_cons_self ..))
  have hL1 : 1 ≤ P.referenceLog s z.re := hL₀.trans hL
  have hpow : (1 + P.referenceLog s z.re) ^ G.bufferPower ≤
      (1 + P.referenceLog s z.re) ^ T.bufferBound :=
    pow_le_pow_right₀ (by linarith) (T.buffer_bound t)
  have hx : M ≤ (Z s).re := by
    calc M ≤ Real.exp (P.referenceLog s z.re) /
          (1 + P.referenceLog s z.re) ^ T.bufferBound := hlarge _ hL
      _ ≤ Real.exp (P.referenceLog s z.re) /
          (1 + P.referenceLog s z.re) ^ G.bufferPower :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hpow
      _ ≤ (Z s).re := G.retained_buffer sign s s z le_rfl hz
  calc (Z s).re ≤ δ * Real.exp (a / W * (Z s).re - B) := hsmall _ hx
    _ ≤ δ * Real.exp ((G.determination sign s).logarithm r z).re :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlog) hδ.le
    _ = δ * ‖flagScales E ((T.test t).input z) r‖ := by
      rw [flagScales_input_eq_scale E (T.test t) hz hbg]
      simp [G, BandDetermination.scale, Complex.norm_exp]

end Hilbert16.OneRateLayers.PrefixLeadModulus
