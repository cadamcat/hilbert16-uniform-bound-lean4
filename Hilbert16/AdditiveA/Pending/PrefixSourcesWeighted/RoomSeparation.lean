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
import Hilbert16.Separation.InnerSourceCosines
import Hilbert16.Separation.OuterPhase
import Hilbert16.Separation.SourceGeometry
/-!
# Separation of the band rooms of a chart test

Beyond a threshold, a band room of positive index meets no room of the other side, and on its own
side only the rooms of indices at least the previous one: the rooms of bands `j` and `j + 2` are
disjoint, because between the side of band `j` and the good contour of band `j + 1` the phase
difference `Im (f_j − f_{j+1})` grows by a fixed multiple of the rate gap, which is large against
the collar and side widths.
Source: `02-flags.tex:581–634` (Lemma flags-contours); `03-separation.tex:114–147`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.Separation

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The owning phase is within a fixed multiple of `ε_j / Λ_j` below `π/2` at heights above the lower edge
of the good collar. (The steps of `Separation.later_cos_le_from_lower_collar` for the owning phase.) -/
private theorem owning_phase_of_lower_collar {P : FreePath F} (geometry : AngularGeometry P)
    {sign : Bool} {j : Fin m} {u v : ℝ}
    (hv : atHeight sign u v ∈ (geometry.room sign j).domain)
    (hlow : (geometry.room sign j).good u - (geometry.room sign j).collarWidth u ≤ v)
    (herror : geometry.error.value u ≤ 1 / 2) :
    Real.pi / 2 - signedPhase geometry sign j j u v ≤
        (Real.pi / 2 + 3 / 2 * geometry.constant) * (geometry.epsilon j / P.rate j u) ∧
      signedPhase geometry sign j j u v < Real.pi / 2 := by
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
  exact ⟨hφv_low, hφv_high⟩

set_option maxHeartbeats 1000000 in
/-- Room separation on chart tests beyond a threshold of the family's comparisons.

Proof sketch. (Other side.) For `0 < j`, `signedHeight sign z > lower_j = good_{j−1} − collar_{j−1} > 0`
(`entering_boundary`, `collar_small`); a room of the other side of positive index has positive
signed height for its side, impossible; the other side's band-0 room has
`signedHeight (!sign) z > -1/Λ_0` (`ChartTestRooms`, fourth clause), i.e. `signedHeight sign z < 1/Λ_0`,
while `lower_j ≥ lower_1 ≥ (3/4) good_0` (lowers increase: `ordered`, `contours_nested`) and
`good_0 ≥ (π/2 − ε_0/Λ_0)/(Λ_0 (1 + err))` (`good_equation`, `good_phase`, `angular_imaginary`), so
`(3/4) good_0 > 1/Λ_0` once `err ≤ 1/10` and `Λ_0 ≥ 10 ε_max` (thresholds: `logarithm` of the last node for
`err ≤ geometry_error ≤ 1/10`, `speed` comparisons; `ε_j ≤ maximumJoinEpsilon j`, `join_epsilon_guard`).
(Same side.) If `z ∈ room j' ∩ room j` with `j' + 2 ≤ j`, then `z ∈ room j'` lies above
`lower_{j'+2} = good_{j'+1} − collar_{j'+1} > side_{j'} + sw_{j'}` (`contours_nested`) and below
`upper_{j'} ≤ side_{j'} + 2 sw_{j'}` (`ChartTestRooms`). On room `j'`: at the side, `side_equation` and
`side_approximation` give `Re barrier ≥ −err`, hence `Im f_{j'} ≤ π/2 + O(L^{−K−1})` there; above it by at most
`2 sw ≤ 4/(C Λ (1+L)^b)` (`ChartTestRooms`) the phase grows by at most `2 sw Λ_{j'} (1 + err)` (`angular_speed`),
so `Im f_{j'}(z) ≤ π/2 + 8/(C (1+L)^b)`. The vertical segment from height `lower_{j'+2}` to `z` lies in room `j'`,
and `Im f_{j'+1}` increases along it (`angular_speed`, node `j'+1 ≥ j'`); at `lower_{j'+2}`, on room `j'+1`, the
collar (`collar_width_quarter`, `angular_speed`) and `good_equation` give `Im f_{j'+1} ≥ π/2 − 2 ε/Λ_{j'+1}`.
`angular_gap` on room `j'` gives `Im (f_{j'} − f_{j'+1})(z) ≥ h (Λ_{j'} − Λ_{j'+1})(1 − err)` with
`h ≥ (π/2 − 2ε/Λ)/(Λ_{j'+1}(1 + err))` (`angular_imaginary`), and `real_gap_bounds` with a gap threshold `g` gives
`Λ_{j'} − Λ_{j'+1} ≥ g/C`. Hence `(π/2)(g/C)(1 − 3 err) ≤ 2 ε + 8 Λ_{j'+1}/(C(1+L)^b)`, false once
`g ≥ 4 C (ε_max + 1)` and `L` large (`b ≥ sidePower + 2 ≥ 4`, `Λ ≤ C L (1 + log L)^p`, `polylog_bound`).
All thresholds are comparisons of the family (`ChartComparison`, `T.logarithm_comparisons`,
`T.gap_comparisons`, `T.speed_comparisons`); constants are uniform through `geometry_bound`,
`geometry_error_bound`, `buffer_bound`, `polylog_bound`.
Source: `02-flags.tex:581–634`; `03-separation.tex:114–147`. -/
theorem chart_roomSeparation {R : PacketRequest m n k b} {ι : Type} (E : FlagChartExtension C)
    (T : ControlledPacketTests F b R ι) (hrooms : ∀ i, ChartTestRooms E (T.test i)) :
    ∃ H₀ : RateThreshold m,
      (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) →
      ∀ i (sign sign' : Bool) (j j' : Fin m), 0 < j.val → ∀ z,
        z ∈ ((T.test i).geometry.room sign j).domain →
        z ∈ ((T.test i).geometry.room sign' j').domain →
        H.Ready (T.test i).path z.re →
        sign' = sign ∧ j.val ≤ j'.val + 1 := by
  classical
  set M : ℝ := T.commonBound with hM
  have hM0 : 0 < M := T.commonBound_positive
  set Emax : ℝ := ∑ l : Fin m, max 0 (R.maximumJoinEpsilon l) with hEmax
  have hEmax0 : 0 ≤ Emax := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hπ := Real.pi_pos
  have hπ3 := Real.pi_gt_three
  set K : ℝ := Real.pi / 2 + 3 / 2 * M with hK
  have hK0 : 0 < K := by positivity
  set g : ℝ := 4 * K * Emax * M + 1 with hg
  have hg1 : 1 ≤ g := by have : 0 ≤ 4 * K * Emax * M := by positivity
                         linarith
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, ∀ u ≥ u₁, T.geometry_error.value u ≤ 1 / 20 :=
    Filter.eventually_atTop.mp
      (T.geometry_error.tends_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20)))
  rcases Nat.eq_zero_or_pos m with hm0 | hm
  · subst hm0
    exact ⟨⟨[]⟩, fun e he => by simp at he, fun _ _ _ _ _ j => j.elim0⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  let e₀ : RateExpression m × ℝ := (RateExpression.logarithm last, max (Real.exp u₁) g)
  refine ⟨⟨e₀ :: allGapComparisons m g⟩, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons] at he
    rcases he with he | he
    · obtain ⟨t, ht, ht1⟩ := T.logarithm_comparisons last
      exact ⟨t, ht, by rw [he, ht1]⟩
    · obtain ⟨a, c, hac, rfl⟩ := mem_allGapComparisons_local.mp he
      obtain ⟨t, ht, ht1⟩ := T.gap_comparisons a c hac
      exact ⟨t, ht, by rw [ht1]; rfl⟩
  intro H hH i sign sign' j j' hj z hz hz' hready
  set P := (T.test i).path with hP
  set geom := (T.test i).geometry with hgeom
  set u := z.re with hu
  have hcs : geom.commonStart < u := by
    have h1 := hz.1
    rwa [geom.common_start] at h1
  have hst : ∀ (s : Bool) (a : Fin m), (geom.room s a).start < u := fun s a => by
    rw [geom.common_start]; exact hcs
  have hstart : P.start < u := lt_of_le_of_lt geom.path_start hcs
  have hlast : P.smallestNode = last := by
    apply Fin.ext
    have := P.smallest_last
    simp only [last]
    omega
  have hLlast : P.referenceLog last u = Real.exp u := by
    rw [← hlast]; exact P.smallest_log u hstart
  have he₀ : max (Real.exp u₁) g ≤ Real.exp u := by
    have h := hready e₀ (hH e₀ List.mem_cons_self)
    change max (Real.exp u₁) g ≤ P.referenceLog last u at h
    rwa [hLlast] at h
  have hu₁u : u₁ ≤ u := Real.exp_le_exp.mp ((le_max_left _ _).trans he₀)
  have herr : geom.error.value u ≤ 1 / 20 :=
    (T.geometry_error_bound i u ((T.test i).cut_le_re_of_mem_room hz)).trans (hu₁ u hu₁u)
  have herr0 : 0 ≤ geom.error.value u := geom.error.nonnegative u
  have hgap : ∀ a c : Fin m, a < c → g ≤ P.referenceLog a u - P.referenceLog c u := by
    intro a c hac
    have hmem : ((gapExpression a c, g) : RateExpression m × ℝ) ∈ allGapComparisons m g :=
      mem_allGapComparisons_local.mpr ⟨a, c, hac, rfl⟩
    have h := hready _ (hH _ (List.mem_cons_of_mem _ hmem))
    simp only [gapExpression, RateExpression.eval] at h
    linarith
  have hLge : ∀ a : Fin m, Real.exp u ≤ P.referenceLog a u := by
    intro a
    rcases lt_or_eq_of_le (show a ≤ last from Fin.le_def.mpr (by simp only [last]; omega))
      with hlt | heq
    · have := hgap a last hlt
      rw [hLlast] at this
      linarith
    · rw [heq, hLlast]
  have hc0 := geom.constant_positive
  have hcM : geom.constant ≤ M := T.geometry_bound i
  have hratio : ∀ a : Fin m,
      (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon a / P.rate a u) ≤ 1 / 4 := by
    intro a
    have hΛ : Real.exp u / M ≤ P.rate a u := by
      have h1 := (geom.real_rate_bounds sign a a u (hst sign a)).1
      refine le_trans ?_ h1
      calc Real.exp u / M ≤ P.referenceLog a u / M := div_le_div_of_nonneg_right (hLge a) hM0.le
        _ ≤ P.referenceLog a u / geom.constant :=
            div_le_div_of_nonneg_left (by linarith [Real.exp_pos u, hLge a]) hc0 hcM
    have hεa : geom.epsilon a ≤ Emax := by
      refine ((T.test i).join_epsilon_guard a).trans ((le_max_right 0 _).trans ?_)
      exact Finset.single_le_sum (f := fun l : Fin m => max 0 (R.maximumJoinEpsilon l))
        (fun _ _ => le_max_left _ _) (Finset.mem_univ a)
    have hε0 := geom.epsilon_positive a
    have heu : 0 < Real.exp u := Real.exp_pos u
    have h1 : geom.epsilon a / P.rate a u ≤ Emax * M / Real.exp u := by
      calc geom.epsilon a / P.rate a u ≤ geom.epsilon a / (Real.exp u / M) :=
            div_le_div_of_nonneg_left hε0.le (div_pos heu hM0) hΛ
        _ ≤ Emax / (Real.exp u / M) := div_le_div_of_nonneg_right hεa (div_pos heu hM0).le
        _ = Emax * M / Real.exp u := by field_simp
    have h2 : Real.pi / 2 + 3 / 2 * geom.constant ≤ K := by rw [hK]; linarith
    have h3 : K * (Emax * M / Real.exp u) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_iff₀ heu]
      have := (le_max_right _ _).trans he₀
      rw [hg] at this
      nlinarith
    calc (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon a / P.rate a u)
        ≤ K * (Emax * M / Real.exp u) :=
          mul_le_mul h2 h1 (div_nonneg hε0.le (lt_of_lt_of_le (div_pos heu hM0) hΛ).le) hK0.le
      _ ≤ 1 / 4 := h3
  -- heights above a lower collar edge exceed the inverse rate
  have hphase : ∀ (s : Bool) (a : Fin m) (h : ℝ), atHeight s u h ∈ (geom.room s a).domain →
      (geom.room s a).good u - (geom.room s a).collarWidth u ≤ h →
      Real.pi / 2 - signedPhase geom s a a u h ≤
        (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon a / P.rate a u) ∧
      signedPhase geom s a a u h < Real.pi / 2 ∧ 1 < h * P.rate a u := by
    intro s a h hmem hlow
    obtain ⟨h1, h2⟩ := owning_phase_of_lower_collar geom hmem hlow (by linarith)
    have hsmall := (geom.room s a).collar_small u (hst s a)
    have hh0 : 0 ≤ h := by linarith
    have hb := (signedPhase_bounds geom hmem le_rfl hh0).2
    have hr := hratio a
    have hrate := geom.rates_positive s a u (hst s a)
    refine ⟨h1, h2, ?_⟩
    have h3 : Real.pi / 2 - 1 / 4 ≤ h * P.rate a u * (1 + geom.error.value u) := by linarith
    have h4 : h * P.rate a u * (1 + geom.error.value u) ≤ h * P.rate a u * (21 / 20) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hh0 hrate.le)
    nlinarith
  have hcollar_mem : ∀ (s : Bool) (a : Fin m), atHeight s u ((geom.room s a).good u -
      (geom.room s a).collarWidth u) ∈ (geom.room s a).domain := by
    intro s a
    have hord := (geom.room s a).ordered u (hst s a)
    have hcol := (geom.room s a).collar_positive u (hst s a)
    have hsw := (geom.room s a).side_positive u (hst s a)
    refine (atHeight_mem_band_iff _ _ _).mpr ⟨hst s a, hord.1, ?_⟩
    linarith [hord.2.1, hord.2.2]
  have hstep : ∀ (s : Bool) (c : Fin m) (hc : c.val + 1 < m),
      (geom.room s c).lower u < (geom.room s ⟨c.val + 1, hc⟩).lower u ∧
      (geom.room s ⟨c.val + 1, hc⟩).lower u =
        (geom.room s c).good u - (geom.room s c).collarWidth u := by
    intro s c hc
    have hb := geom.entering_boundary s ⟨c.val + 1, hc⟩ (Nat.succ_pos _) u hcs
    have hc' : (⟨c.val + 1 - 1, by omega⟩ : Fin m) = c := Fin.ext (by simp)
    rw [hc'] at hb
    rw [hb]
    exact ⟨((geom.room s c).ordered u (hst s c)).1, rfl⟩
  -- the two sides
  have hside : sign' = sign := by
    by_contra hs
    have hs' : sign' = !sign := by cases sign <;> cases sign' <;> simp_all
    have hv := Hilbert16.Separation.signedHeight_positive_of_nonroot geom hj hz
    have hsh : signedHeight sign' z = -signedHeight sign z := by
      rw [hs']; cases sign <;> simp [signedHeight, lateralSign]
    by_cases hj'0 : 0 < j'.val
    · have := Hilbert16.Separation.signedHeight_positive_of_nonroot geom hj'0 hz'
      linarith
    · have hj'0' : j'.val = 0 := by omega
      have h4 := (hrooms i).2.2.2 sign' j' hj'0' u hz'.1
      have h5 := hz'.2.1
      rw [hsh] at h5
      obtain ⟨l, hlv⟩ : ∃ l : Fin m, l.val = j.val - 1 := ⟨⟨j.val - 1, by omega⟩, rfl⟩
      have hjl : (⟨l.val + 1, by omega⟩ : Fin m) = j := Fin.ext (by simp only; omega)
      have hlow := (hstep sign l (by omega)).2
      rw [hjl] at hlow
      have h6 := hz.2.1
      rw [hlow] at h6
      obtain ⟨-, -, h7⟩ := hphase sign l _ (hcollar_mem sign l) le_rfl
      have hrate_le : P.rate l u ≤ P.rate j' u := by
        rcases lt_or_eq_of_le (show j' ≤ l from Fin.le_def.mpr (by omega)) with hlt | heq
        · exact (geom.real_rate_order sign j j' l u hz.1 hlt).le
        · rw [heq]
      have hrate0 := geom.rates_positive sign' j' u hz'.1
      have hsmall := (geom.room sign l).collar_small u (hst sign l)
      have hh0 : 0 < (geom.room sign l).good u - (geom.room sign l).collarWidth u := by linarith
      have h8 : 1 < ((geom.room sign l).good u - (geom.room sign l).collarWidth u) *
          P.rate j' u := lt_of_lt_of_le h7 (mul_le_mul_of_nonneg_left hrate_le hh0.le)
      have h9 : signedHeight sign z < 1 / P.rate j' u := by linarith
      have h10 : ((geom.room sign l).good u - (geom.room sign l).collarWidth u) < 1 / P.rate j' u :=
        lt_trans h6 h9
      rw [lt_div_iff₀ hrate0] at h10
      linarith
  subst hside
  refine ⟨rfl, ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hl1 : j'.val + 1 < m := by omega
  set l : Fin m := ⟨j'.val + 1, hl1⟩ with hl
  have hj'l : j' < l := Fin.lt_def.mpr (by simp only [hl]; omega)
  set h₀ := (geom.room sign' l).good u - (geom.room sign' l).collarWidth u with hh₀
  -- the lower boundaries increase with the band
  have hmono : ∀ t : ℕ, ∀ ht : j'.val + 2 + t < m,
      (geom.room sign' ⟨j'.val + 2, by omega⟩).lower u ≤
        (geom.room sign' ⟨j'.val + 2 + t, ht⟩).lower u := by
    intro t
    induction t with
    | zero => intro ht; exact le_rfl
    | succ t ih =>
        intro ht
        exact (ih (by omega)).trans (hstep sign' ⟨j'.val + 2 + t, by omega⟩ ht).1.le
  have hjeq : (⟨j'.val + 2 + (j.val - (j'.val + 2)), by omega⟩ : Fin m) = j :=
    Fin.ext (by simp only; omega)
  have hlowj := hmono (j.val - (j'.val + 2)) (by omega)
  rw [hjeq] at hlowj
  have hlow2 := (hstep sign' l (by simp only [hl]; omega)).2
  have hl2 : (⟨l.val + 1, by simp only [hl]; omega⟩ : Fin m) = ⟨j'.val + 2, by omega⟩ :=
    Fin.ext (by simp only [hl])
  rw [hl2] at hlow2
  set v := signedHeight sign' z with hv
  have hv₀ : h₀ < v := by
    have := hz.2.1
    linarith
  have hzv : atHeight sign' u v ∈ (geom.room sign' j').domain := by
    rw [hv, hu, atHeight_signedHeight]; exact hz'
  have hvmem := (atHeight_mem_band_iff _ _ _).mp hzv
  -- the lower collar edge of band `l` lies in room `j'`
  have hlow_j' : (geom.room sign' j').lower u < h₀ := by
    have hord := (geom.room sign' j').ordered u (hst sign' j')
    have hnest := geom.contours_nested sign' j' hl1 u hcs
    have hcol := (geom.room sign' j').collar_positive u (hst sign' j')
    have hsw := (geom.room sign' j').side_positive u (hst sign' j')
    rw [hh₀]
    linarith [hord.1, hord.2.1]
  have hw_j' : atHeight sign' u h₀ ∈ (geom.room sign' j').domain :=
    (atHeight_mem_band_iff _ _ _).mpr ⟨hst sign' j', hlow_j', lt_trans hv₀ hvmem.2.2⟩
  have hw_l : atHeight sign' u h₀ ∈ (geom.room sign' l).domain := hcollar_mem sign' l
  obtain ⟨hφl, -, hh₀rate⟩ := hphase sign' l h₀ hw_l le_rfl
  have hsmall := (geom.room sign' l).collar_small u (hst sign' l)
  have hh₀pos : 0 ≤ h₀ := by rw [hh₀]; linarith
  -- the phases of `l` in the determinations of `j'` and `l` agree at the collar edge
  have hagree : signedPhase geom sign' j' l u h₀ = signedPhase geom sign' l l u h₀ := by
    have hA0 := signedPhase_nonnegative geom hw_j' hj'l.le hh₀pos (by linarith)
    have hA1 := signedPhase_lt_pi_div_two geom hw_j' hj'l.le (by linarith)
    have hB0 := signedPhase_nonnegative geom hw_l le_rfl hh₀pos (by linarith)
    have hB1 := signedPhase_lt_pi_div_two geom hw_l le_rfl (by linarith)
    have hexp : Complex.exp ((geom.determination sign' j').logarithm l (atHeight sign' u h₀)) =
        Complex.exp ((geom.determination sign' l).logarithm l (atHeight sign' u h₀)) := by
      have e1 := flagScales_input_eq_scale E (T.test i) hw_j'
        ((hrooms i).1 sign' j' _ hw_j') l
      have e2 := flagScales_input_eq_scale E (T.test i) hw_l
        ((hrooms i).1 sign' l _ hw_l) l
      rw [BandDetermination.scale] at e1 e2
      rw [← e1, ← e2]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.re_ofNat, Complex.im_ofNat] at him
    have hdiff : signedPhase geom sign' j' l u h₀ - signedPhase geom sign' l l u h₀ =
        lateralSign sign' * (2 * Real.pi * n) := by
      simp only [signedPhase]
      rw [him]
      ring
    have habs : |signedPhase geom sign' j' l u h₀ - signedPhase geom sign' l l u h₀| < Real.pi / 2 := by
      rw [abs_lt]; constructor <;> linarith
    rw [hdiff, abs_mul] at habs
    have hls : |lateralSign sign'| = 1 := by cases sign' <;> simp [lateralSign]
    rw [hls, one_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at habs
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      linarith
    rw [hn0] at hdiff
    simp only [Int.cast_zero, mul_zero] at hdiff
    linarith
  -- the phase of `l` grows up to `z` in room `j'`
  have hmonoφ : signedPhase geom sign' j' l u h₀ ≤ signedPhase geom sign' j' l u v :=
    ((signedPhase_strictMonoOn geom (hst sign' j') hj'l.le (by linarith)).monotoneOn
      ⟨hlow_j', lt_trans hv₀ hvmem.2.2⟩ ⟨hvmem.2.1, hvmem.2.2⟩ hv₀.le)
  have hvpos : 0 ≤ v := le_trans hh₀pos hv₀.le
  have hown := signedPhase_lt_pi_div_two geom hzv le_rfl (by linarith)
  have hgapb := (signedPhase_gap_bounds geom hzv hj'l hvpos).1
  have hrl := geom.rates_positive sign' l u (hst sign' l)
  have hrord := geom.real_rate_order sign' j' j' l u (hst sign' j') hj'l
  have hgapL := (geom.real_gap_bounds sign' j' j' l u (hst sign' j') hj'l).1
  have hgapg := hgap j' l hj'l
  have hr := hratio l
  -- `v · (Λ_{j'} − Λ_l) · (1 − err) < (π/2 + 3C/2) ε_l / Λ_l` and `v Λ_l > 1`
  have hkey : v * (P.rate j' u - P.rate l u) * (1 - geom.error.value u) <
      (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon l / P.rate l u) := by linarith
  have hvΛ : 1 < v * P.rate l u :=
    lt_of_lt_of_le hh₀rate (mul_le_mul_of_nonneg_right hv₀.le hrl.le)
  set D := P.rate j' u - P.rate l u with hD
  have hD0 : 0 < D := by rw [hD]; linarith
  have hεl := geom.epsilon_positive l
  have hεE : geom.epsilon l ≤ Emax := by
    refine ((T.test i).join_epsilon_guard l).trans ((le_max_right 0 _).trans ?_)
    exact Finset.single_le_sum (f := fun l : Fin m => max 0 (R.maximumJoinEpsilon l))
      (fun _ _ => le_max_left _ _) (Finset.mem_univ l)
  -- multiply through by `Λ_l`
  have hk2 : D * (19 / 20) < (Real.pi / 2 + 3 / 2 * geom.constant) * geom.epsilon l := by
    have e1 : (Real.pi / 2 + 3 / 2 * geom.constant) * (geom.epsilon l / P.rate l u) * P.rate l u =
        (Real.pi / 2 + 3 / 2 * geom.constant) * geom.epsilon l := by
      have hrl' : P.rate l u ≠ 0 := hrl.ne'
      rw [mul_assoc, div_mul_cancel₀ _ hrl']
    have e2 : D * (19 / 20) ≤ v * D * (1 - geom.error.value u) * P.rate l u := by
      have : v * D * (1 - geom.error.value u) * P.rate l u =
          (v * P.rate l u) * D * (1 - geom.error.value u) := by ring
      rw [this]
      have h1 : D * (19 / 20) ≤ D * (1 - geom.error.value u) :=
        mul_le_mul_of_nonneg_left (by linarith) hD0.le
      have h2 : D * (1 - geom.error.value u) ≤ (v * P.rate l u) * (D * (1 - geom.error.value u)) :=
        le_mul_of_one_le_left (mul_nonneg hD0.le (by linarith)) hvΛ.le
      linarith
    have e3 := mul_lt_mul_of_pos_right hkey hrl
    linarith
  have hKc : (Real.pi / 2 + 3 / 2 * geom.constant) * geom.epsilon l ≤ K * Emax :=
    mul_le_mul (by rw [hK]; linarith) hεE hεl.le hK0.le
  have hLD : P.referenceLog j' u - P.referenceLog l u ≤ geom.constant * D := by
    rw [div_le_iff₀ hc0] at hgapL; linarith
  have hfin : geom.constant * D ≤ M * (2 * K * Emax) := by
    have h1 : D ≤ 2 * K * Emax := by nlinarith
    exact mul_le_mul hcM h1 hD0.le hM0.le
  rw [hg] at hgapg
  nlinarith

end Hilbert16.AdditiveA
