import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Sources.DependentModulus
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.Separation.CutoffGtCosines
import Hilbert16.Separation.GoodPhase
/-! # Current real scales and admissible cutoff costs -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation
  Hilbert16.OneRateLayers.PrefixLeadModulus

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

/-- A cut on the last logarithm makes the common angular error small at every room point. -/
theorem error_threshold (T : ControlledPacketTests F b R ι) (hm : 0 < m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j z, z ∈ ((T.test i).geometry.room sign j).domain →
        H.Ready (T.test i).path z.re → (T.test i).geometry.error.value z.re ≤ ε := by
  obtain ⟨U, hU⟩ : ∃ U, ∀ u ≥ U, T.geometry_error.value u ≤ ε :=
    Filter.mem_atTop_sets.mp (T.geometry_error.tends_zero (Iic_mem_nhds hε))
  let last : Fin m := ⟨m - 1, by omega⟩
  let H : RateThreshold m := ⟨[(.logarithm last, Real.exp U)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    have heq : e = (.logarithm last, Real.exp U) := List.mem_singleton.mp he
    obtain ⟨t, ht, hteq⟩ := T.logarithm_comparisons last
    exact ⟨t, ht, by rw [heq]; exact hteq.symm⟩
  · intro i sign j z hz hready
    have hstart : (T.test i).path.start < z.re := by
      have h := hz.1
      rw [(T.test i).geometry.common_start] at h
      exact (T.test i).geometry.path_start.trans_lt h
    have hlast : (T.test i).path.smallestNode = last := by
      apply Fin.ext
      have h := (T.test i).path.smallest_last
      simp only [last]
      omega
    have hlog := hready (.logarithm last, Real.exp U) (by simp [H])
    change Real.exp U ≤ (T.test i).path.referenceLog last z.re at hlog
    rw [← hlast, (T.test i).path.smallest_log z.re hstart, Real.exp_le_exp] at hlog
    exact (T.geometry_error_le_of_mem_room hz).trans (hU z.re hlog)

/-- A valid dependent cutoff cost dominates its current real scale, for both simple and
cosine costs, uniformly over the rooms. Source: `08-mixed.tex:1185–1214`. -/
theorem current_cost_small (E : FlagChartExtension D)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (r : Fin m) (hr : r ∉ Set.range F.freeNode) (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun _K H => ∀ i sign (j : Fin m) z,
      r < j → (∀ l, l < j → F.coefficient r l = 0) →
      z ∈ ((T.test i).geometry.room sign j).domain → H.Ready (T.test i).path z.re →
      ∀ cos : Option (Fin m), (∀ l, cos = some l → j ≤ l) →
        (((T.test i).geometry.determination sign j).scale j z).re ≤
          δ * mechanismCost E r cos ((T.test i).input z) := by
  obtain ⟨s, hrs, ha, hzero⟩ := F.leading r hr
  obtain ⟨K₀, H₀, hH₀, hmod⟩ :=
    dependent_prefix_modulus_small E T hrooms r s hr ha hzero δ hδ
  obtain ⟨He, hHe, herr⟩ := error_threshold T (by have := r.isLt; omega) (1 / 2) (by norm_num)
  refine ⟨K₀, ⟨H₀.comparisons ++ He.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hH₀ e he
    · exact hHe e he
  · intro K H hK hH i sign j z hrj hbefore hz hready cos hc
    have hjs : j ≤ s := by
      by_contra h
      exact ha.ne' (hbefore s (lt_of_not_ge h))
    have hready₀ : H₀.Ready (T.test i).path z.re :=
      fun e he => hready e (hH e (List.mem_append_left _ he))
    have hreadye : He.Ready (T.test i).path z.re :=
      fun e he => hready e (hH e (List.mem_append_right _ he))
    have hnorm := hmod K H hK (fun e he => hH e (List.mem_append_left _ he))
      i sign j z hrj hjs hz hready
    let G := (T.test i).geometry
    let B := G.determination sign j
    have hscale : ∀ l, flagScales E ((T.test i).input z) l = B.scale l z :=
      flagScales_input_eq_scale E (T.test i) hz ((hrooms i).1 sign j z hz)
    rw [hscale r] at hnorm
    have hnormj : ‖B.scale j z‖ = Real.exp (B.logarithm j z).re := by
      rw [BandDetermination.scale, Complex.norm_exp]
    have hre : (B.scale j z).re = ‖B.scale j z‖ * Real.cos (B.logarithm j z).im := by
      rw [hnormj, BandDetermination.scale, Complex.exp_re]
    have hcosj : 0 ≤ Real.cos (B.logarithm j z).im := by
      have hbuf := G.retained_buffer sign j j z le_rfl hz
      have hL := G.reference_positive sign j j z.re hz.1
      have hp : 0 < (B.scale j z).re :=
        (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)).trans_le hbuf
      rw [hre, hnormj] at hp
      exact (pos_of_mul_pos_right hp (Real.exp_pos _).le).le
    cases cos with
    | none =>
      have hcost : mechanismCost E r none ((T.test i).input z) = ‖B.scale r z‖ := by
        simp only [mechanismCost, hscale, mul_one]
      rw [hcost]
      exact (Complex.re_le_norm _).trans hnorm
    | some l =>
      have hl : j ≤ l := hc l rfl
      have hheight : 0 ≤ signedHeight sign z :=
        (signedHeight_positive_of_nonroot G (by have := Fin.lt_def.mp hrj; omega) hz).le
      have hcos := cos_later_ge_cos_earlier G hz le_rfl hl hheight
        (lt_of_le_of_lt (herr i sign j z hz hreadye) (by norm_num))
      have hcost : mechanismCost E r (some l) ((T.test i).input z) =
          ‖B.scale r z‖ * Real.cos (B.logarithm l z).im := by
        simp only [mechanismCost, hscale, BandDetermination.scale, Complex.norm_exp,
          Complex.exp_re]
        rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
      calc (B.scale j z).re = ‖B.scale j z‖ * Real.cos (B.logarithm j z).im := hre
        _ ≤ (δ * ‖B.scale r z‖) * Real.cos (B.logarithm j z).im :=
          mul_le_mul_of_nonneg_right hnorm hcosj
        _ ≤ (δ * ‖B.scale r z‖) * Real.cos (B.logarithm l z).im :=
          mul_le_mul_of_nonneg_left hcos (mul_nonneg hδ.le (norm_nonneg _))
        _ = δ * mechanismCost E r (some l) ((T.test i).input z) := by
          rw [hcost]
          ring

/-- The cutoff cost is positive on its room, since its secondary scale is retained. -/
theorem mechanismCost_positive (E : FlagChartExtension D) (T : PacketTest F n b R)
    (hrooms : ChartTestRooms E T) {sign : Bool} {j : Fin m} {z : ℂ}
    (hz : z ∈ (T.geometry.room sign j).domain) (r : Fin m) (cos : Option (Fin m))
    (hc : ∀ l, cos = some l → j ≤ l) :
    0 < mechanismCost E r cos (T.input z) := by
  have hscale : ∀ l, flagScales E (T.input z) l =
      (T.geometry.determination sign j).scale l z :=
    flagScales_input_eq_scale E T hz (hrooms.1 sign j z hz)
  have hnorm : ∀ l, 0 < ‖flagScales E (T.input z) l‖ := by
    intro l
    rw [hscale l, BandDetermination.scale, Complex.norm_exp]
    exact Real.exp_pos _
  cases cos with
  | none => simpa only [mechanismCost, mul_one] using hnorm r
  | some l =>
    have hL := T.geometry.reference_positive sign j l z.re hz.1
    have hre : 0 < (flagScales E (T.input z) l).re := by
      rw [hscale l]
      exact (div_pos (Real.exp_pos _) (pow_pos (by linarith) _)).trans_le
        (T.geometry.retained_buffer sign j l z (hc l rfl) hz)
    exact mul_pos (hnorm r) (div_pos hre (hnorm l))

/-- The admissible cutoff baseline is the chart cost at the test input. -/
theorem cutoff_baseline_eq_cost {Tag : Type} (C : PacketCore Tag F n b)
    (E : FlagChartExtension D) (T : PacketTest F n b R) (hrooms : ChartTestRooms E T)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain)
    (c : C.Cutoff) (r : Fin m) (hr : r < j) (hd : r ∉ Set.range F.freeNode)
    (hl : ∀ l, l < j → F.coefficient r l = 0)
    (cos : Option (Fin m)) (hc : ∀ l, cos = some l → j ≤ l) :
    (SourceMechanism.cutoff c r hr hd hl cos hc).baseline sign T z =
      mechanismCost E r cos (T.input z) := by
  have hscale : ∀ l, flagScales E (T.input z) l =
      (T.geometry.determination sign j).scale l z :=
    flagScales_input_eq_scale E T hz (hrooms.1 sign j z hz)
  have hnode : ‖flagScales E (T.input z) r‖ =
      Real.exp ((T.geometry.determination sign j).logarithm r z).re := by
    rw [hscale r, BandDetermination.scale, Complex.norm_exp]
  cases cos with
  | none => simp only [SourceMechanism.baseline, mechanismCost, hnode, mul_one]
  | some l =>
    have hcos : (flagScales E (T.input z) l).re / ‖flagScales E (T.input z) l‖ =
        Real.cos ((T.geometry.determination sign j).logarithm l z).im := by
      rw [hscale l, BandDetermination.scale, Complex.exp_re, Complex.norm_exp]
      exact mul_div_cancel_left₀ _ (Real.exp_pos _).ne'
    simp only [SourceMechanism.baseline, mechanismCost, hnode, hcos]

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
