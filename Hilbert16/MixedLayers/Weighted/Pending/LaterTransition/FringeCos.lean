import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveBelowVertical
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.FringeCosine
import Hilbert16.MixedLayers.Weighted.PoleMarginDefs
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# Fringe scale real-part bound against scale modulus

On the fringe of band `j`, the phase `Im (logarithm j z)` lies in `(-π/2, π/2)` and its cosine is
at most `2 ε_j / Λ_j`. Consequently, for any `ε > 0`, beyond a rate threshold the real part of the
band scale is at most `ε` times its modulus.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private lemma positive_cos_phase_propagates_fringe {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.Icc (min a b) (max a b)))
    (hcos : ∀ x ∈ Set.Icc (min a b) (max a b), 0 < Real.cos (f x))
    (ha : f a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    f b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  by_cases hab : a ≤ b
  · have hf' : ContinuousOn f (Set.Icc a b) := by
      simpa [min_eq_left hab, max_eq_right hab] using hf
    have hcos' : ∀ x ∈ Set.Icc a b, 0 < Real.cos (f x) := by
      intro x hx
      exact hcos x (by simpa [min_eq_left hab, max_eq_right hab] using hx)
    constructor
    · by_contra h
      have hb : f b ≤ -(Real.pi / 2) := le_of_not_gt h
      have hc : -(Real.pi / 2) ∈ Set.Icc (f b) (f a) := ⟨hb, ha.1.le⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hab hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact (lt_irrefl _ hcx)
    · by_contra h
      have hb : Real.pi / 2 ≤ f b := le_of_not_gt h
      have hc : Real.pi / 2 ∈ Set.Icc (f a) (f b) := ⟨ha.2.le, hb⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact (lt_irrefl _ hcx)
  · have hba : b ≤ a := (le_total b a).resolve_right hab
    have hf' : ContinuousOn f (Set.Icc b a) := by
      simpa [min_eq_right hba, max_eq_left hba] using hf
    have hcos' : ∀ x ∈ Set.Icc b a, 0 < Real.cos (f x) := by
      intro x hx
      exact hcos x (by simpa [min_eq_right hba, max_eq_left hba] using hx)
    constructor
    · by_contra h
      have hb : f b ≤ -(Real.pi / 2) := le_of_not_gt h
      have hc : -(Real.pi / 2) ∈ Set.Icc (f b) (f a) := ⟨hb, ha.1.le⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hba hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_neg, Real.cos_pi_div_two] at hcx
      exact (lt_irrefl _ hcx)
    · by_contra h
      have hb : Real.pi / 2 ≤ f b := le_of_not_gt h
      have hc : Real.pi / 2 ∈ Set.Icc (f a) (f b) := ⟨ha.2.le, hb⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hba hf' hc
      have hcx := hcos' x hx
      rw [hfx, Real.cos_pi_div_two] at hcx
      exact (lt_irrefl _ hcx)

private lemma atHeight_re_fringe (sign : Bool) (u v : ℝ) :
    (atHeight sign u v).re = u := by
  simp [atHeight]

private lemma signedHeight_atHeight_fringe (sign : Bool) (u v : ℝ) :
    signedHeight sign (atHeight sign u v) = v := by
  cases sign <;> simp [signedHeight, atHeight, lateralSign]

private lemma atHeight_signedHeight_fringe (sign : Bool) (z : ℂ) :
    atHeight sign z.re (signedHeight sign z) = z := by
  cases sign <;> apply Complex.ext <;> simp [signedHeight, atHeight, lateralSign]

private lemma atHeight_mem_band_iff_fringe {sign : Bool} (B : BandRoom sign) (u v : ℝ) :
    atHeight sign u v ∈ B.domain ↔ B.start < u ∧ B.lower u < v ∧ v < B.upper u := by
  simp [BandRoom.domain, atHeight_re_fringe, signedHeight_atHeight_fringe]

/-- On any band room, the own phase `Im (logarithm j z)` lies in the principal interval
`(-π/2, π/2)`. -/
theorem own_phase_principal {P : FreePath F} (G : AngularGeometry P)
    {sign : Bool} {j : Fin m} {z : ℂ} (hz : z ∈ (G.room sign j).domain) :
    ((G.determination sign j).logarithm j z).im ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  let u := z.re
  have hroomstart : (G.room sign j).start < u := hz.1
  have hscalePositive (w : ℂ) (hw : w ∈ (G.room sign j).domain) :
      0 < ((G.determination sign j).scale j w).re := by
    have hlog := G.reference_positive sign j j w.re hw.1
    have hden : 0 < (1 + P.referenceLog j w.re) ^ G.bufferPower := by
      apply pow_pos
      linarith [hlog]
    have hquot : 0 < P.scale j w.re / (1 + P.referenceLog j w.re) ^ G.bufferPower :=
      div_pos (Real.exp_pos _) hden
    exact lt_of_lt_of_le hquot (G.retained_buffer sign j j w le_rfl hw)
  have hcosRoom (w : ℂ) (hw : w ∈ (G.room sign j).domain) :
      0 < Real.cos (((G.determination sign j).logarithm j w).im) := by
    have hrePos := hscalePositive w hw
    rw [BandDetermination.scale, Complex.exp_re] at hrePos
    exact pos_of_mul_pos_right hrePos (Real.exp_pos _).le
  let t₀ : ℝ := (G.room sign j).good u
  have hord := (G.room sign j).ordered u hroomstart
  have hcollar := (G.room sign j).collar_positive u hroomstart
  have hside := (G.room sign j).side_positive u hroomstart
  have ht₀Bounds : (G.room sign j).start < u ∧
      (G.room sign j).lower u < t₀ ∧ t₀ < (G.room sign j).upper u :=
    ⟨hroomstart, by dsimp [t₀]; linarith [hord.1, hcollar],
      by dsimp [t₀]; linarith [hord.2.1, hord.2.2, hcollar, hside]⟩
  let f : ℝ → ℝ := fun s => ((G.determination sign j).logarithm j (atHeight sign u s)).im
  have hphase₀ : f t₀ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have hgph := G.good_phase sign j u hroomstart
    dsimp [f, t₀]
    cases sign <;> simp [lateralSign] at hgph <;> constructor <;> linarith [hgph.1, hgph.2]
  let v := signedHeight sign z
  have hzline : atHeight sign u v = z := atHeight_signedHeight_fringe sign z
  have hzroomline : atHeight sign u v ∈ (G.room sign j).domain := by
    rw [hzline]
    exact hz
  have hzBounds : (G.room sign j).start < u ∧
      (G.room sign j).lower u < v ∧ v < (G.room sign j).upper u :=
    (atHeight_mem_band_iff_fringe (G.room sign j) u v).1 hzroomline
  have hpoints : ∀ s ∈ Set.Icc (min t₀ v) (max t₀ v),
      atHeight sign u s ∈ (G.room sign j).domain := by
    intro s hs
    apply (atHeight_mem_band_iff_fringe (G.room sign j) u s).2
    exact ⟨hroomstart, (lt_min ht₀Bounds.2.1 hzBounds.2.1).trans_le hs.1,
      hs.2.trans_lt (max_lt ht₀Bounds.2.2 hzBounds.2.2)⟩
  have hlogContinuous : ContinuousOn
      (fun w : ℂ => ((G.determination sign j).logarithm j w).im)
      ((G.determination sign j).domain) := by
    have hlog : ContinuousOn ((G.determination sign j).logarithm j)
        ((G.determination sign j).domain) :=
      ((G.determination sign j).logarithm_smooth j).continuousOn
    exact Complex.continuous_im.continuousOn.comp hlog
      (by intro w hw; exact Set.mem_univ _)
  have hlineContinuous : Continuous (fun s : ℝ => atHeight sign u s) := by
    unfold atHeight
    fun_prop
  have hphaseContinuous : ContinuousOn f (Set.Icc (min t₀ v) (max t₀ v)) :=
    hlogContinuous.comp hlineContinuous.continuousOn
      (fun s hs => G.domain_inside sign j (hpoints s hs))
  have hcosSlice : ∀ s ∈ Set.Icc (min t₀ v) (max t₀ v), 0 < Real.cos (f s) :=
    fun s hs => hcosRoom _ (hpoints s hs)
  have hphaseTarget := positive_cos_phase_propagates_fringe hphaseContinuous hcosSlice hphase₀
  change ((G.determination sign j).logarithm j (atHeight sign u v)).im ∈ _ at hphaseTarget
  rwa [hzline] at hphaseTarget

/-- On the fringe of band `j`, beyond a rate threshold with `ChartComparison` comparisons, the real
part of the band's own scale is at most `ε` times its modulus. -/
theorem fringe_scale_re_le_mul_norm (j : Fin m) (W : PacketRequest m n k b) (M : ℝ) (pw : ℕ)
    (εm : VanishingModulus) (ε : ℝ) (hε : 0 < ε) :
    ∃ H : RateThreshold m, (∀ e ∈ H.comparisons, ChartComparison e) ∧
      ∀ T : PacketTest F n b W, TestControls M pw εm T →
      ∀ sign z, z ∈ (T.geometry.room sign j).fringe → H.Ready T.path z.re →
        ((T.geometry.determination sign j).scale j z).re ≤
          ε * ‖(T.geometry.determination sign j).scale j z‖ := by
  have hm : 0 < m := j.pos
  let last : Fin m := ⟨m - 1, by omega⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, ∀ u ≥ U, εm.value u ≤ (1 / 4 : ℝ) :=
    Filter.mem_atTop_sets.mp (εm.tends_zero (Iic_mem_nhds (by norm_num)))
  let thresholdLog : ℝ := max 1 (2 * M * W.maximumJoinEpsilon j / ε)
  let H : RateThreshold m := ⟨[
    (RateExpression.logarithm j, thresholdLog),
    (RateExpression.logarithm last, Real.exp U)]⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    simp [H] at he
    rcases he with rfl | rfl
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inl ⟨last, rfl⟩
  intro T hT sign z hz hready
  let G := T.geometry
  let u := z.re
  have hroomStart : (G.room sign j).start < u := hz.1.1
  have hcommon : G.commonStart < u := by
    rw [← G.common_start sign j]
    exact hroomStart
  have hpathStart : T.path.start < u := lt_of_le_of_lt G.path_start hcommon
  have hreadyJ : thresholdLog ≤ T.path.referenceLog j u := by
    have h := hready (RateExpression.logarithm j, thresholdLog) (by simp [H])
    simpa [RateExpression.eval] using h
  have hreadyLast : Real.exp U ≤ T.path.referenceLog last u := by
    have h := hready (RateExpression.logarithm last, Real.exp U) (by simp [H])
    simpa [RateExpression.eval] using h
  have hsmallest : T.path.smallestNode = last := by
    apply Fin.ext
    dsimp [last]
    have h := T.path.smallest_last
    omega
  have hUu : U ≤ u := by
    rw [← hsmallest, T.path.smallest_log u hpathStart, Real.exp_le_exp] at hreadyLast
    exact hreadyLast
  have herr : G.error.value u ≤ (1 / 4 : ℝ) :=
    (hT.2.2.2 u hcommon.le).trans (hU u hUu)
  have hMpos : 0 < M := lt_of_lt_of_le G.constant_positive hT.1
  have hepsBound : G.epsilon j ≤ W.maximumJoinEpsilon j := T.join_epsilon_guard j
  have hlogNonneg : 0 ≤ T.path.referenceLog j u :=
    le_trans (by linarith [le_max_left 1 (2 * M * W.maximumJoinEpsilon j / ε)]) hreadyJ
  have hdiv : T.path.referenceLog j u / M ≤ T.path.referenceLog j u / G.constant :=
    div_le_div_of_nonneg_left hlogNonneg G.constant_positive hT.1
  have hlarge : 2 * M * W.maximumJoinEpsilon j / ε ≤ T.path.referenceLog j u :=
    (le_max_right _ _).trans hreadyJ
  have hrateLower : 2 * W.maximumJoinEpsilon j / ε ≤ T.path.rate j u := by
    have hratio : 2 * W.maximumJoinEpsilon j / ε ≤ T.path.referenceLog j u / M := by
      rw [le_div_iff₀ hMpos]
      have h1 : 2 * W.maximumJoinEpsilon j / ε * M = 2 * M * W.maximumJoinEpsilon j / ε := by ring
      rw [h1]
      exact hlarge
    exact hratio.trans (hdiv.trans (G.real_rate_bounds sign j j u hroomStart).1)
  have hratePos : 0 < T.path.rate j u := G.rates_positive sign j u hroomStart
  have hprin : ((G.determination sign j).logarithm j z).im ∈
      Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    own_phase_principal G hz.1
  have hcosLe : Real.cos ((G.determination sign j).logarithm j z).im ≤
      2 * G.epsilon j / T.path.rate j u :=
    fringe_cos_phase_le G hz herr hprin
  have hcosEps : Real.cos ((G.determination sign j).logarithm j z).im ≤ ε := by
    refine hcosLe.trans ?_
    rw [div_le_iff₀ hratePos]
    have h2 : 2 * G.epsilon j ≤ 2 * W.maximumJoinEpsilon j := by linarith [hepsBound]
    have h3 : 2 * W.maximumJoinEpsilon j ≤ ε * T.path.rate j u := by
      have := (div_le_iff₀ hε).mp hrateLower
      linarith
    linarith
  have hscaleRe : ((G.determination sign j).scale j z).re =
      ‖(G.determination sign j).scale j z‖ *
        Real.cos ((G.determination sign j).logarithm j z).im := by
    rw [BandDetermination.scale, Complex.exp_re, Complex.norm_exp]
  rw [hscaleRe, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hcosEps (norm_nonneg _)

end Hilbert16.MixedLayers
