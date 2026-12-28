import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Slice
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BarrierReGeOne
import Hilbert16.OneRateLayers.PathSupply.Pending.SuppliedFreeContinueFamily.BarrierSlope
/-! # The side of a later contour setup lies less than half a side width above an earlier side -/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint Hilbert16.FlagContours

/-- On the same path and with the same band determination, a contour setup with a larger side
weight and the same side power has its side less than half an old side width above the side of an
earlier angular geometry, where the earlier error is small and the own scale dominates the earlier
constants: the larger weight moves the side inward, and the barrier falls steeply past the old side.

Proof sketch. Write `t₀ := (G₀.room sign j).side u`, `z₀ := atHeight sign u t₀`, `b` the barrier
of the setup (`(D₀.barrier j T.w T.K)`, real part along the vertical line), `s' := T.side sign j u`,
`ℓ₁ := T.lroot sign j 1 u`, `ℓ₂ := T.lroot sign j 2 u`, `X := exp (f_j u) Λ_j(u)`.
(a) `z₀` is in the old room (`G₀.ordered`, `signedHeight_atHeight`, `atHeight_re`) and
`0 < t₀` (`collar_small`, `ordered`, `side_positive`). (b) `Re b(t₀) ≤ e₀ := G₀.error.value u`:
`Re (D₀.barrier j G₀.sideWeight G₀.sidePower z₀) ≤ Re (G₀.sideDefining sign j z₀) + e₀ = e₀`
(`G₀.side_equation`, `G₀.side_approximation`, `hd`, `Complex.re_le_norm` of the difference), and the
setup barrier is smaller: by `barrier_re` (FlagContours/Band.lean:200) the difference is
`-(T.w - G₀.sideWeight) Σ_{i>j} Re Z_i(z₀) ≤ 0` (`hw`, `hK`, each `Re Z_i(z₀) > 0` by
`G₀.retained_buffer` and `hd`). (c) Cases. If `ℓ₂ ≤ t₀`: `s' < ℓ₂` (`T.side_spec`) and
`sideWidth > 0` conclude. If `t₀ < ℓ₁`: then `|t₀| ≤ 2/Λ_j` (`T.lroot_spec`), the phase is strictly
increasing on the broad range (`th_strictMonoOn`, `th_zero`), so `0 < θ(t₀) < θ(ℓ₁) =
arccos (T.ε j/(2Λ_j))` and `cos θ(t₀) > T.ε j/(2Λ_j)` (`Real.cos_lt_cos_of_nonneg_of_le_pi`,
`Real.cos_arccos`); `barrier_re_ge_one` (with `T.reg hu`, `T.hC`, `T.hP`, `T.hw`, `T.hwt`,
`(T.hε j)`, `T.hεmin`, `T.hK2`) gives `1 ≤ Re b(t₀) ≤ e₀ ≤ 1/100`, impossible. If
`ℓ₁ ≤ t₀ < ℓ₂` and `t₀ < s'`: every `t ∈ Icc t₀ s'` lies in `Icc ℓ₁ ℓ₂`, so
`T.window_props sign j hu` gives the window hypotheses of `barrier_re_le_sub_slope`, whence
`0 = Re b(s') ≤ Re b(t₀) - X/2 (s' - t₀) ≤ e₀ - X/2 (s' - t₀)` and
`s' - t₀ ≤ 2 e₀ / X ≤ 1 / (50 X)`. With `hlarge` and `G₀.side_width_lower`,
`1/(50 X) < 1 / (2 G₀.constant Λ_j (1 + f_j)^bp) ≤ sideWidth / 2`. Otherwise `s' ≤ t₀`. -/
theorem setup_side_lt_old {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
    {D₀ : BandDetermination P} {N : ℕ} {width start : ℝ}
    {H : PathEstimates P (fun _ _ => D₀) N width start} (T : Setup H)
    (G₀ : AngularGeometry P) (hd : ∀ sign j, G₀.determination sign j = D₀)
    (hw : G₀.sideWeight ≤ T.w) (hK : G₀.sidePower = T.K)
    (sign : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) (hu₀ : G₀.commonStart < u)
    (he₀ : G₀.error.value u ≤ 1 / 100)
    (hlarge : 400 * G₀.constant * (1 + P.referenceLog j u) ^ G₀.bufferPower ≤
      Real.exp (P.referenceLog j u)) :
    T.side sign j u < (G₀.room sign j).side u + (G₀.room sign j).sideWidth u / 2 := by
  have hs0 : (G₀.room sign j).start < u := by rw [G₀.common_start sign j]; exact hu₀
  obtain ⟨hgood0, hcol⟩ := (G₀.room sign j).collar_small u hs0
  obtain ⟨hlow, hgs, hsu⟩ := (G₀.room sign j).ordered u hs0
  have hcw : 0 < (G₀.room sign j).collarWidth u := (G₀.room sign j).collar_positive u hs0
  have hsw : 0 < (G₀.room sign j).sideWidth u := (G₀.room sign j).side_positive u hs0
  have hΛ : 50 ≤ P.rate j u := T.rate_ge_50 hu j
  have hΛpos : 0 < P.rate j u := by linarith
  have hfpos : 1 < P.referenceLog j u := G₀.reference_positive sign j j u hs0
  have hcpos : 0 < G₀.constant := G₀.constant_positive
  have ht₀pos : 0 < (G₀.room sign j).side u := by linarith
  have hz0 : atHeight sign u ((G₀.room sign j).side u) ∈ (G₀.room sign j).domain := by
    simp only [BandRoom.domain, Set.mem_ofPred_eq, atHeight_re, signedHeight_atHeight]
    exact ⟨hs0, by linarith, by linarith⟩
  -- The old side barrier is at most the old error on the old side.
  have hsd := G₀.side_equation sign j u hs0
  have hap := G₀.side_approximation sign j _ hz0
  rw [hd sign j, atHeight_re] at hap
  have hre0 : (D₀.barrier j G₀.sideWeight G₀.sidePower
      (atHeight sign u ((G₀.room sign j).side u))).re ≤ G₀.error.value u := by
    have h1 := Complex.abs_re_le_norm (G₀.sideDefining sign j
      (atHeight sign u ((G₀.room sign j).side u)) -
      D₀.barrier j G₀.sideWeight G₀.sidePower (atHeight sign u ((G₀.room sign j).side u)))
    rw [Complex.sub_re, hsd, zero_sub, abs_neg] at h1
    linarith [le_abs_self (D₀.barrier j G₀.sideWeight G₀.sidePower
      (atHeight sign u ((G₀.room sign j).side u))).re]
  rw [hK] at hre0
  -- The later setup barrier is at most the old one, since its weight is larger.
  have hS : 0 ≤ ∑ i ∈ Finset.univ.filter (j < ·),
      (D₀.scale i (atHeight sign u ((G₀.room sign j).side u))).re := by
    apply Finset.sum_nonneg
    intro i hi
    have hji : j < i := (Finset.mem_filter.1 hi).2
    have hb := G₀.retained_buffer sign j i (atHeight sign u ((G₀.room sign j).side u)) hji.le hz0
    rw [atHeight_re, hd sign j] at hb
    have h1 : 0 < 1 + P.referenceLog i u := by linarith [G₀.reference_positive sign j i u hs0]
    exact le_trans (div_nonneg (Real.exp_pos _).le (pow_nonneg h1.le _)) hb
  have hcmp : (D₀.barrier j T.w T.K (atHeight sign u ((G₀.room sign j).side u))).re ≤
      (D₀.barrier j G₀.sideWeight T.K (atHeight sign u ((G₀.room sign j).side u))).re := by
    rw [barrier_re, barrier_re]
    nlinarith [mul_nonneg (sub_nonneg.2 hw) hS]
  have hb0 : (D₀.barrier j T.w T.K (atHeight sign u ((G₀.room sign j).side u))).re ≤ 1 / 100 :=
    le_trans hcmp (le_trans hre0 he₀)
  obtain ⟨-, hsl2, hsb⟩ := T.side_spec sign j hu
  rcases le_or_gt (T.side sign j u) ((G₀.room sign j).side u) with hle | hlt
  · linarith
  rcases lt_or_ge ((G₀.room sign j).side u) (T.lroot sign j 1 u) with hlt1 | hle1
  · -- The old side lies below the window: the later barrier would be at least one there.
    exfalso
    have hpos2 : 0 < 2 / P.rate j u := div_pos two_pos (by linarith)
    obtain ⟨-, hℓ1lt, hℓ1θ⟩ := T.lroot_spec sign j 1 hu
    have hℓ1abs : |T.lroot sign j 1 u| ≤ 2 / P.rate j u := T.abs_lroot_le sign j 1 hu
    have ha0 : |(0 : ℝ)| ≤ 2 / P.rate j u := by rw [abs_zero]; exact hpos2.le
    have ht0abs : |(G₀.room sign j).side u| ≤ 2 / P.rate j u :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hθ0 := th_zero H (by linarith [T.hw]) sign (le_refl j) (T.start_lt hu)
    have hθpos := (T.th_lt_iff hu sign (le_refl j) ha0 ht0abs).2 ht₀pos
    rw [hθ0] at hθpos
    have hθlt := (T.th_lt_iff hu sign (le_refl j) ht0abs hℓ1abs).2 hlt1
    have hyπ := Real.arccos_le_pi (T.level j 1 u)
    rw [← hℓ1θ] at hyπ
    have hlev := Real.cos_arccos (x := T.level j 1 u)
      (by linarith [T.level_pos hu j 1]) (by linarith [T.level_le hu j 1])
    rw [← hℓ1θ] at hlev
    have hlevdef : T.level j 1 u = T.ε j / (2 * P.rate j u) := rfl
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi hθpos.le hyπ hθlt
    have hbig := barrier_re_ge_one (T.reg hu) T.hC T.hP T.hw T.hwt (T.hε j).1 (T.hε j).2
      T.hεmin sign j T.hK2 ht0abs (by linarith [hc, hlev, hlevdef])
    linarith [hbig, hb0]
  · -- The old side lies in the window: the slope bound applies between the two sides.
    have hslope := barrier_re_le_sub_slope (T.reg hu) T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh
      (T.ε_pos j).le sign j T.hK2 T.hK4 hlt.le
      (fun t ht => T.window_props sign j hu ⟨le_trans hle1 ht.1, le_trans ht.2 hsl2.le⟩)
    have hX : Real.exp (P.referenceLog j u) * P.rate j u / 2 *
        (T.side sign j u - (G₀.room sign j).side u) ≤ 1 / 100 := by
      linarith [hslope, hsb, hb0]
    have hq : 0 < G₀.constant * P.rate j u * (1 + P.referenceLog j u) ^ G₀.bufferPower :=
      mul_pos (mul_pos hcpos hΛpos) (pow_pos (by linarith) _)
    have hX400 : 400 * (G₀.constant * P.rate j u * (1 + P.referenceLog j u) ^ G₀.bufferPower) ≤
        Real.exp (P.referenceLog j u) * P.rate j u := by
      have := mul_le_mul_of_nonneg_right hlarge hΛpos.le
      linarith
    have hdpos : 0 < T.side sign j u - (G₀.room sign j).side u := by linarith
    have hmain := mul_le_mul_of_nonneg_right hX400 hdpos.le
    have hsw1 : 1 ≤ (G₀.room sign j).sideWidth u *
        (G₀.constant * P.rate j u * (1 + P.referenceLog j u) ^ G₀.bufferPower) :=
      (div_le_iff₀ hq).1 (G₀.side_width_lower sign j u hs0)
    have key : (G₀.constant * P.rate j u * (1 + P.referenceLog j u) ^ G₀.bufferPower) *
        (2 * (T.side sign j u - (G₀.room sign j).side u)) <
        (G₀.constant * P.rate j u * (1 + P.referenceLog j u) ^ G₀.bufferPower) *
          (G₀.room sign j).sideWidth u := by
      nlinarith
    have h2 := lt_of_mul_lt_mul_left key hq.le
    linarith

end Hilbert16.OneRateLayers.PathSupply
