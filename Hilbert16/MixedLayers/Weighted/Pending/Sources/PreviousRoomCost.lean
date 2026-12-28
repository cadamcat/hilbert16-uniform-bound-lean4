import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CollarCosine
import Hilbert16.MixedLayers.Weighted.Pending.Sources.CurrentCost
import Hilbert16.OneRateLayers.ChartResponse
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.OneRateLayers.Pending.PrefixLeadModulus.Thresholds
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.JoinEnvelope
/-! # Cutoff costs on the preceding room overlap -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation
  Hilbert16.OneRateLayers.PrefixLeadModulus

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {D : RealFlagCoordinates F n b} {R : PacketRequest m n k b} {ι : Type}

/-- The current real scale of the preceding room is negligible against a cutoff cost whose
node is that preceding index. Source: `04-calculus.tex:455–489`. -/
theorem previous_room_cost_small (E : FlagChartExtension D)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i))
    (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
    EventuallyInThreshold T fun _K H => ∀ i sign (r j : Fin m) z,
      r.val + 1 = j.val → z ∈ ((T.test i).geometry.room sign j).domain →
      z ∈ ((T.test i).geometry.room sign r).domain → H.Ready (T.test i).path z.re →
      ∀ cos : Option (Fin m), (∀ l, cos = some l → j ≤ l) →
        (((T.test i).geometry.determination sign r).scale r z).re ≤
          δ * mechanismCost E r cos ((T.test i).input z) := by
  let M := max 1 T.commonBound
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : 0 < M := zero_lt_one.trans_le hM1
  let B : ℝ := ∑ l : Fin m, max 0 (R.maximumJoinEpsilon l)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  let Cphase : ℝ := Real.pi / 2 + 3 / 2 * M
  have hCp : 0 < Cphase := by dsimp [Cphase]; positivity
  let L : ℝ := 6 * Cphase * B * M / δ + 1
  have hL : 1 ≤ L := by
    have h : 0 ≤ 6 * Cphase * B * M / δ := by positivity
    dsimp [L]
    linarith
  let Hlevel := raiseComparisonThreshold (⟨[]⟩ : RateThreshold m) T.threshold L
  have hHlevel := raised_expressions T (⟨[]⟩ : RateThreshold m) (by simp) L
  obtain ⟨He, hHe, herr⟩ := error_threshold T hm (1 / 2) (by norm_num)
  refine ⟨0, ⟨Hlevel.comparisons ++ He.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHlevel e he
    · exact hHe e he
  · intro K H _ hH i sign r j z hrj hz hz' hready cos hc
    let P := (T.test i).path
    let G := (T.test i).geometry
    let Det := G.determination sign r
    have hreadyLevel : Hlevel.Ready P z.re :=
      fun e he => hready e (hH e (List.mem_append_left _ he))
    have hreadyError : He.Ready P z.re :=
      fun e he => hready e (hH e (List.mem_append_right _ he))
    have herror : G.error.value z.re ≤ 1 / 2 := herr i sign r z hz' hreadyError
    have hGM : G.constant ≤ M := (T.geometry_bound i).trans (le_max_right _ _)
    have hε : G.epsilon r ≤ B := by
      refine ((T.test i).join_epsilon_guard r).trans ((le_max_right 0 _).trans ?_)
      exact Finset.single_le_sum (f := fun l : Fin m => max 0 (R.maximumJoinEpsilon l))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ r)
    have hnum : (Real.pi / 2 + 3 / 2 * G.constant) * G.epsilon r ≤ Cphase * B :=
      mul_le_mul (by dsimp [Cphase]; linarith) hε (G.epsilon_positive r).le hCp.le
    have hj : 0 < j.val := by omega
    have hstart : G.commonStart < z.re := by
      have h := hz.1
      rwa [G.common_start] at h
    have hprev : (⟨j.val - 1, by omega⟩ : Fin m) = r := by
      apply Fin.ext
      change j.val - 1 = r.val
      omega
    have hlower := G.entering_boundary sign j hj z.re hstart
    rw [hprev] at hlower
    have hlow : (G.room sign r).good z.re - (G.room sign r).collarWidth z.re ≤
        signedHeight sign z := by
      have h := hz.2.1
      rw [hlower] at h
      exact h.le
    have hheight : 0 ≤ signedHeight sign z :=
      (signedHeight_positive_of_nonroot G hj hz).le
    have hscale : ∀ l, flagScales E ((T.test i).input z) l = Det.scale l z :=
      flagScales_input_eq_scale E (T.test i) hz' ((hrooms i).1 sign r z hz')
    have hre : (Det.scale r z).re = ‖Det.scale r z‖ * Real.cos (Det.logarithm r z).im := by
      simp only [BandDetermination.scale, Complex.exp_re, Complex.norm_exp]
    have hr : 0 < P.rate r z.re := G.rates_positive sign r z.re hz'.1
    have hpay : 6 * Cphase * B * M ≤ δ * L := by
      have heq : δ * L = 6 * Cphase * B * M + δ := by
        dsimp [L]
        field_simp
        <;> ring
      rw [heq]
      linarith
    cases cos with
    | none =>
      have hs : L ≤ P.rate r z.re := raised_ready_speed T (⟨[]⟩ : RateThreshold m) hreadyLevel r
      have hδrate : Cphase * B ≤ δ * P.rate r z.re := by
        have h := mul_le_mul_of_nonneg_left hs hδ.le
        have hBM := mul_le_mul_of_nonneg_left hM1 (mul_nonneg hCp.le hB)
        nlinarith
      have hcos : Real.cos (Det.logarithm r z).im ≤ δ := by
        have hupper := owning_cosine_upper G hz' hlow herror
        have hnum' : (Real.pi / 2 + 3 / 2 * G.constant) * G.epsilon r ≤ δ * P.rate r z.re :=
          hnum.trans hδrate
        have hquot : (Real.pi / 2 + 3 / 2 * G.constant) * (G.epsilon r / P.rate r z.re) ≤ δ := by
          rw [← mul_div_assoc, div_le_iff₀ hr]
          exact hnum'
        exact hupper.trans hquot
      have hcost : mechanismCost E r none ((T.test i).input z) = ‖Det.scale r z‖ := by
        simp only [mechanismCost, hscale, mul_one]
      rw [hre, hcost]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hcos (norm_nonneg (Det.scale r z))
    | some l =>
      have hrl : r < l := Fin.lt_def.mpr (by have h := Fin.le_def.mp (hc l rfl); omega)
      have hg : L ≤ P.referenceLog r z.re - P.referenceLog l z.re :=
        raised_ready_gap T (⟨[]⟩ : RateThreshold m) hreadyLevel r l hrl
      have hgap := (G.real_gap_bounds sign r r l z.re hz'.1 hrl).1
      have hgap0 : 0 ≤ P.rate r z.re - P.rate l z.re :=
        sub_nonneg.mpr (G.real_rate_order sign r r l z.re hz'.1 hrl).le
      have hmg : L ≤ M * (P.rate r z.re - P.rate l z.re) := by
        have h := (div_le_iff₀ G.constant_positive).mp hgap
        have h' : P.referenceLog r z.re - P.referenceLog l z.re ≤
            G.constant * (P.rate r z.re - P.rate l z.re) := by nlinarith
        exact hg.trans (h'.trans (mul_le_mul_of_nonneg_right hGM hgap0))
      have hnum' : 6 * (Real.pi / 2 + 3 / 2 * G.constant) * G.epsilon r ≤
          δ * (P.rate r z.re - P.rate l z.re) := by
        have h := mul_le_mul_of_nonneg_left hmg hδ.le
        have h' := mul_le_mul_of_nonneg_left hnum (by norm_num : (0 : ℝ) ≤ 6)
        have h'' : (6 * Cphase * B) * M ≤
            (δ * (P.rate r z.re - P.rate l z.re)) * M := by nlinarith [hpay, h]
        have h''' := le_of_mul_le_mul_right h'' hM
        nlinarith
      have hcos := collar_cosine_ratio G hz' hrl hlow hheight herror δ hδ.le hnum'
      have hcost : mechanismCost E r (some l) ((T.test i).input z) =
          ‖Det.scale r z‖ * Real.cos (Det.logarithm l z).im := by
        simp only [mechanismCost, hscale, BandDetermination.scale, Complex.norm_exp,
          Complex.exp_re]
        rw [mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
      rw [hre, hcost]
      have h := mul_le_mul_of_nonneg_left hcos (norm_nonneg (Det.scale r z))
      simpa [mul_assoc, mul_left_comm] using h

end Hilbert16.MixedLayers.MixedWeightedChart.SourceFactory
