import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.CutoffNodes
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.OneRateLayers.ChartRoomThresholds
import Hilbert16.OneRateLayers.Pending.FlagScalesInput
import Hilbert16.Separation.CollarPhases
import Hilbert16.Separation.FringeComparisons
import Hilbert16.Separation.GoodPhase
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.SourceGeometry
/-!
# The cosine of a band phase above its good contour

On the part of the room of band `r` that also lies in the room of band `r + 1` (heights above
`good_r − collar_r`), the phase `Im f_r` lies between `π/2 − 2 ε_r/Λ_r` and `π/2 + O(L_r^{-b})`, so the real
part of the band's own scale is a vanishing fraction of its modulus.
Source: `02-flags.tex:581–597`; `04-calculus.tex:466–475`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The owning cosine is at most a fixed multiple of `ε_j / Λ_j` at heights above the lower edge of the
good collar. (The steps of `Separation.later_cos_le_from_lower_collar` for the owning phase.) -/
private theorem owning_cos_le_of_lower_collar {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hlow : (geometry.room sign j).good u - (geometry.room sign j).collarWidth u ≤ v)
    (herror : geometry.error.value u ≤ 1 / 2) :
    Real.cos (((geometry.determination sign j).logarithm j (atHeight sign u v)).im) ≤
      (Real.pi / 2 + 3 / 2 * geometry.constant) * (geometry.epsilon j / P.rate j u) := by
  have hu : (geometry.room sign j).start < u := by simpa only [atHeight_re] using hv.1
  have hΛ := geometry.rates_positive sign j u hu
  have hε := geometry.epsilon_positive j
  have hπ := Real.pi_pos
  have hπ4 := Real.pi_lt_four
  have hC := geometry.constant_positive
  set Λ := P.rate j u with hΛdef
  set err := geometry.error.value u with herr
  have herr0 : 0 ≤ err := geometry.error.nonnegative u
  set good := (geometry.room sign j).good u with hgooddef
  set collar := (geometry.room sign j).collarWidth u with hcollardef
  have hsmall := (geometry.room sign j).collar_small u hu
  have hcollar0 := (geometry.room sign j).collar_positive u hu
  have hcollarup := geometry.collar_width_upper sign j u hu
  have hordered := (geometry.room sign j).ordered u hu
  have hgoodmem := (atHeight_mem_band_iff _ _ _).mp (good_height_mem_band (geometry.room sign j) hu)
  have hvmem := (atHeight_mem_band_iff _ _ _).mp hv
  -- the good phase
  set φg := signedPhase geometry sign j j u good with hφg
  have hφgmem : 0 < φg ∧ φg < Real.pi / 2 := geometry.good_phase sign j u hu
  have hcosg : Real.cos φg = geometry.epsilon j / Λ := by
    rw [hφg, cos_signedPhase]; exact geometry.good_equation sign j u hu
  have hy : Real.pi / 2 - φg ≤ Real.pi / 2 * (geometry.epsilon j / Λ) := by
    have hsin : Real.sin (Real.pi / 2 - φg) = geometry.epsilon j / Λ := by
      rw [Real.sin_pi_div_two_sub, hcosg]
    have h := Real.mul_le_sin (by linarith) (by linarith : Real.pi / 2 - φg ≤ Real.pi / 2)
    rw [hsin] at h
    have h2 : 2 / Real.pi * (Real.pi / 2 - φg) * (Real.pi / 2) = Real.pi / 2 - φg := by
      field_simp
    have h3 := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ Real.pi / 2)
    linarith
  -- the owning phase at the point
  set w := min v good with hw
  have hwmem : w ∈ Ioo ((geometry.room sign j).lower u) ((geometry.room sign j).upper u) := by
    constructor
    · rcases le_total v good with h | h
      · rw [hw, min_eq_left h]; exact hvmem.2.1
      · rw [hw, min_eq_right h]; exact hgoodmem.2.1
    · exact (min_le_right _ _).trans_lt hgoodmem.2.2
  have hwv : w ≤ v := min_le_left _ _
  have hwg : w ≤ good := min_le_right _ _
  have hgw : good - w ≤ collar := by
    rcases le_total v good with h | h
    · rw [hw, min_eq_left h]; linarith
    · rw [hw, min_eq_right h]; linarith
  have hmono := (signedPhase_strictMonoOn geometry hu le_rfl (by linarith)).monotoneOn
  have hφw : signedPhase geometry sign j j u w ≤ signedPhase geometry sign j j u v :=
    hmono hwmem ⟨hvmem.2.1, hvmem.2.2⟩ hwv
  have hmv := signedPhase_sub_le geometry (l := j) hu le_rfl hwmem ⟨hgoodmem.2.1, hgoodmem.2.2⟩ hwg
  have hcollarphase : Λ * (1 + err) * (good - w) ≤ 3 / 2 * geometry.constant *
      (geometry.epsilon j / Λ) := by
    have h1 : Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * collar := by
      have hgw0 : 0 ≤ good - w := by linarith
      have := mul_le_mul_of_nonneg_left (by linarith : 1 + err ≤ 3 / 2) hΛ.le
      calc Λ * (1 + err) * (good - w) ≤ Λ * (3 / 2) * (good - w) :=
            mul_le_mul_of_nonneg_right this hgw0
        _ ≤ Λ * (3 / 2) * collar := mul_le_mul_of_nonneg_left hgw (by positivity)
    have h2 : Λ * (3 / 2) * collar ≤ Λ * (3 / 2) * (geometry.constant * geometry.epsilon j / Λ ^ 2) :=
      mul_le_mul_of_nonneg_left hcollarup (by positivity)
    have h3 : Λ * (3 / 2) * (geometry.constant * geometry.epsilon j / Λ ^ 2) =
        3 / 2 * geometry.constant * (geometry.epsilon j / Λ) := by field_simp
    linarith
  have hφv_low : Real.pi / 2 - signedPhase geometry sign j j u v ≤
      (Real.pi / 2 + 3 / 2 * geometry.constant) * (geometry.epsilon j / Λ) := by
    linarith
  have hφv_high : signedPhase geometry sign j j u v < Real.pi / 2 := by
    rcases le_total good v with h | h
    · exact (signedPhase_mem_first_quadrant_of_ge_good geometry hu ⟨h, hvmem.2.2⟩
        (by linarith)).2
    · exact (hmono ⟨hvmem.2.1, hvmem.2.2⟩ ⟨hgoodmem.2.1, hgoodmem.2.2⟩ h).trans_lt hφgmem.2
  rw [← cos_signedPhase, ← Real.sin_pi_div_two_sub]
  have hs := Real.sin_le (by linarith : 0 ≤ Real.pi / 2 - signedPhase geometry sign j j u v)
  linarith

/-- Beyond a threshold, at a point of the room of band `r` that lies in the room of band `r + 1`,
the real part of the scale of node `r` is at most a vanishing modulus times its modulus.

Proof sketch. Write `S_r = (det sign r).scale r z` (`flagScales_input_eq_scale` with the first clause of
`ChartTestRooms`) and `φ := Im ((det sign r).logarithm r z)`, so `|Re S_r| = ‖S_r‖ |cos φ|`. The height of `z`
exceeds `lower_{r+1} = good_r − collar_r` (`entering_boundary`) and is below `upper_r ≤ side_r + 2 sw_r`
(`ChartTestRooms`). Along the vertical segment of room `r` the phase increases (`angular_speed`, rate
`Λ_r (1 ± err)`): at `good_r` it equals `arccos (ε_r/Λ_r)` (`good_equation`, `good_phase`), so at
`good_r − collar_r` it is `≥ π/2 − (π/2) ε_r/Λ_r − collar_r Λ_r (1 + err) ≥ π/2 − 2 ε_r/Λ_r`
(`collar_width_quarter`); at the side `side_equation`, `side_approximation` and `retained_buffer` give
`Re S_r ≥ Re (S_r / f_r^K) − err`, hence `φ ≤ π/2 + O(L^{−K−1})` there, and above the side by at most `2 sw_r`
the phase grows by at most `4 (1 + err)/(C (1+L_r)^b)`. So `|cos φ| ≤ 2 ε_max/Λ_r + 8/(C (1+L_r)^b)`; with
`Λ_r ≥ L_r/C`, `L_r ≥ L_last = e^u` (gap thresholds, `smallest_log`) take
`ψ u := 2 C ε_max e^{-u} + 8 C e^{-u}` (constants through `geometry_bound`, `buffer_bound`,
`join_epsilon_guard`).
Source: `02-flags.tex:581–597`; `04-calculus.tex:466–475`. -/
theorem chart_fringeCosine {R : PacketRequest m n k b} {ι : Type} (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i)) :
    ∃ ψ : VanishingModulus, ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i (sign : Bool) (r : Fin m) (h : r.val + 1 < m) z,
        z ∈ ((T.test i).geometry.room sign r).domain →
        z ∈ ((T.test i).geometry.room sign ⟨r.val + 1, h⟩).domain →
        H.Ready (T.test i).path z.re →
        |(flagScales E ((T.test i).input z) r).re| ≤
          ψ.value z.re * ‖flagScales E ((T.test i).input z) r‖ := by
  classical
  set M : ℝ := T.commonBound with hM
  have hM0 : 0 < M := T.commonBound_positive
  set Emax : ℝ := ∑ l : Fin m, max 0 (R.maximumJoinEpsilon l) with hEmax
  have hEmax0 : 0 ≤ Emax := Finset.sum_nonneg fun _ _ => le_max_left _ _
  let ψ : VanishingModulus :=
    { value := fun u => (Real.pi / 2 + 3 / 2 * M) * Emax * M * Real.exp (-u)
      nonnegative := fun u => by have := Real.pi_pos; positivity
      tends_zero := by
        have h := Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
          ((Real.pi / 2 + 3 / 2 * M) * Emax * M)
        simpa using h }
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, T.geometry_error.value u ≤ 1 / 2 :=
    Filter.eventually_atTop.mp
      (T.geometry_error.tends_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    exact ⟨ψ, ⟨[]⟩, fun e he => by simp at he, fun _ _ _ _ r => r.elim0⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  let e₀ : RateExpression m × ℝ := (RateExpression.logarithm last, Real.exp u₁)
  refine ⟨ψ, ⟨e₀ :: allGapComparisons m 0⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with he | he
    · obtain ⟨t, ht, ht1⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, by rw [he, ht1]⟩
    · obtain ⟨a, c, hac, rfl⟩ := mem_allGapComparisons_local.mp he
      obtain ⟨t, ht, ht1⟩ := T.gap_comparisons a c hac
      exact ⟨t, ht, by rw [ht1]; rfl⟩
  intro H hH i sign r hr1 z hz hz' hready
  set P := (T.test i).path with hP
  set geom := (T.test i).geometry with hgeom
  set u := z.re with hu
  have hcs : geom.commonStart < u := by
    have h1 := hz.1
    rwa [geom.common_start] at h1
  have hstart : P.start < u := lt_of_le_of_lt geom.path_start hcs
  have hlast : P.smallestNode = last := by
    apply Fin.ext
    have := P.smallest_last
    simp only [last]
    omega
  have hLlast : P.referenceLog last u = Real.exp u := by
    rw [← hlast]; exact P.smallest_log u hstart
  have hu₁u : u₁ ≤ u := by
    have h := hready e₀ (hH e₀ List.mem_cons_self)
    change Real.exp u₁ ≤ P.referenceLog last u at h
    rw [hLlast] at h
    exact Real.exp_le_exp.mp h
  have herr : geom.error.value u ≤ 1 / 2 :=
    (T.geometry_error_bound i u ((T.test i).cut_le_re_of_mem_room hz)).trans (hu₁ u hu₁u)
  have hLr : Real.exp u ≤ P.referenceLog r u := by
    rcases lt_or_eq_of_le (show r ≤ last from Fin.le_def.mpr (by simp only [last]; omega))
      with hlt | heq
    · have hg : ((gapExpression r last, (0 : ℝ)) : RateExpression m × ℝ) ∈
          allGapComparisons m 0 := mem_allGapComparisons_local.mpr ⟨r, last, hlt, rfl⟩
      have h := hready _ (hH _ (List.mem_cons_of_mem _ hg))
      simp only [gapExpression, RateExpression.eval] at h
      rw [hLlast] at h
      linarith
    · rw [heq, hLlast]
  have hc0 := geom.constant_positive
  have hcM : geom.constant ≤ M := T.geometry_bound i
  have hΛ : Real.exp u / M ≤ P.rate r u := by
    have h1 := (geom.real_rate_bounds sign r r u hz.1).1
    refine le_trans ?_ h1
    calc Real.exp u / M ≤ P.referenceLog r u / M := div_le_div_of_nonneg_right hLr hM0.le
      _ ≤ P.referenceLog r u / geom.constant :=
          div_le_div_of_nonneg_left (by linarith [Real.exp_pos u]) hc0 hcM
  have hεr : geom.epsilon r ≤ Emax := by
    refine ((T.test i).join_epsilon_guard r).trans ((le_max_right 0 _).trans ?_)
    exact Finset.single_le_sum (f := fun l : Fin m => max 0 (R.maximumJoinEpsilon l))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ r)
  -- the height of `z` is above the lower edge of the good collar of band `r`
  have hlow : (geom.room sign r).good u - (geom.room sign r).collarWidth u ≤
      signedHeight sign z := by
    have hb := geom.entering_boundary sign ⟨r.val + 1, hr1⟩ (Nat.succ_pos _) u hcs
    have hr' : (⟨r.val + 1 - 1, by omega⟩ : Fin m) = r := Fin.ext (by simp)
    rw [hr'] at hb
    have := hz'.2.1
    rw [hb] at this
    exact this.le
  have hv : atHeight sign u (signedHeight sign z) ∈ (geom.room sign r).domain := by
    rw [hu, atHeight_signedHeight]; exact hz
  have hcos := owning_cos_le_of_lower_collar geom hv hlow herr
  rw [hu, atHeight_signedHeight] at hcos
  have hcos0 : 0 ≤ Real.cos (((geom.determination sign r).logarithm r z).im) := by
    refine le_trans ?_ (Hilbert16.Separation.retained_cosine_lower_bound geom le_rfl hz)
    have := geom.reference_positive sign r r z.re hz.1
    positivity
  have hbound : (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon r / P.rate r u) ≤
      ψ.value u := by
    change _ ≤ (Real.pi / 2 + 3 / 2 * M) * Emax * M * Real.exp (-u)
    have hrate0 : 0 < P.rate r u := lt_of_lt_of_le (div_pos (Real.exp_pos u) hM0) hΛ
    have hε0 := geom.epsilon_positive r
    have h1 : geom.epsilon r / P.rate r u ≤ Emax * M * Real.exp (-u) := by
      calc geom.epsilon r / P.rate r u ≤ geom.epsilon r / (Real.exp u / M) :=
            div_le_div_of_nonneg_left hε0.le (div_pos (Real.exp_pos u) hM0) hΛ
        _ ≤ Emax / (Real.exp u / M) :=
            div_le_div_of_nonneg_right hεr (div_pos (Real.exp_pos u) hM0).le
        _ = Emax * M * Real.exp (-u) := by
            rw [Real.exp_neg]; field_simp
    have h2 : Real.pi / 2 + 3 / 2 * geom.constant ≤ Real.pi / 2 + 3 / 2 * M := by linarith
    have hπ := Real.pi_pos
    calc (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon r / P.rate r u)
        ≤ (Real.pi / 2 + 3 / 2 * M) * (Emax * M * Real.exp (-u)) :=
          mul_le_mul h2 h1 (div_nonneg hε0.le hrate0.le) (by positivity)
      _ = (Real.pi / 2 + 3 / 2 * M) * Emax * M * Real.exp (-u) := by ring
  rw [flagScales_input_eq_scale E (T.test i) hz ((hrooms i).1 sign r z hz) r,
    BandDetermination.scale, Complex.exp_re, Complex.norm_exp,
    abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hcos0), mul_comm (ψ.value z.re)]
  exact mul_le_mul_of_nonneg_left (hcos.trans hbound) (Real.exp_pos _).le

end Hilbert16.AdditiveA
