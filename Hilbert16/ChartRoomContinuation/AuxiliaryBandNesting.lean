import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.Nesting
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.RoomEst
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
/-! # Nesting with an increased good-contour cosine level -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FlagContours.Setup

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} (T : Setup H)

/-- The lower edge of a collar about the doubled cosine level remains at
height at least `0.98/Λ`. Its phase deficit is at most `3.5ε/Λ`. -/
theorem auxiliary_collar_lower (sign : Bool) (j : Fin m) {u g : ℝ}
    (hu : T.S0 < u) (hg0 : 0 < g) (hg2 : g ≤ 2 / P.rate j u)
    (hg : th (D sign j) sign j u g = Real.arccos (2 * T.ε j / P.rate j u)) :
    (98 / 100) / P.rate j u ≤ g - T.cw j u ∧
      Real.pi / 2 - (7 / 2) * T.ε j / P.rate j u ≤
        th (D sign j) sign j u (g - T.cw j u) := by
  let L := P.rate j u
  let e := T.ε j
  have hL : 0 < L := (T.reg hu).rate_pos' j
  have hL50 : 50 ≤ L := T.rate_ge_50 hu j
  have he : 0 < e := T.ε_pos j
  have heHalf : e ≤ 1 / 2 := (T.hε j).2
  have hlevel : 0 ≤ 2 * e / L := by positivity
  have hlevelSmall : 2 * e / L ≤ 1 / 50 := by
    rw [div_le_iff₀ hL]
    linarith
  have hπ₁ : 3.14 < Real.pi := Real.pi_gt_d2
  have hπ₂ : Real.pi < 3.15 := Real.pi_lt_d2
  have arc := (pi_div_two_sub_arccos hlevel (hlevelSmall.trans (by norm_num))).2
  have arcLower : (3 / 2 : ℝ) ≤ Real.arccos (2 * e / L) := by
    have := mul_le_mul_of_nonneg_left hlevelSmall (by positivity : 0 ≤ Real.pi / 2)
    linarith
  have err := T.err_le hu
  have gabs : |g| ≤ 2 / L := by simpa [abs_of_pos hg0] using hg2
  have zeroAbs : |(0 : ℝ)| ≤ 2 / L := by rw [abs_zero]; positivity
  have phaseZero := th_zero H (by linarith [T.hw]) sign (le_refl j) (T.start_lt hu)
  have gSpeed := (th_diff_bounds (T.reg hu) T.hw sign (le_refl j) hg0.le zeroAbs gabs).2
  rw [hg, phaseZero, sub_zero, sub_zero] at gSpeed
  have gLarge : 1 / L ≤ g := by
    rw [div_le_iff₀ hL]
    have speed := mul_le_mul_of_nonneg_right
      (show 1 + H.error.value u ≤ 101 / 100 by linarith) (mul_pos hL hg0).le
    change Real.arccos (2 * e / L) ≤ (1 + H.error.value u) * L * g at gSpeed
    nlinarith only [speed, gSpeed, arcLower]
  have collarSmall : T.cw j u ≤ (2 / 100) / L := by
    calc
      T.cw j u ≤ T.good sign j u / 100 := T.cw_small sign j hu
      _ ≤ (2 / 100) / L := by
        rw [show (2 / 100 : ℝ) / L = (2 / L) / 100 by ring]
        exact div_le_div_of_nonneg_right (T.good_bounds sign j hu).2.le (by norm_num)
  let s := g - T.cw j u
  have lower : (98 / 100) / L ≤ s := by
    rw [show (98 / 100 : ℝ) / L = 1 / L - (2 / 100) / L by ring]
    exact sub_le_sub gLarge collarSmall
  have hs : 0 < s := lt_of_lt_of_le (by positivity) lower
  have hsle : s ≤ g := sub_le_self _ (T.cw_pos j hu).le
  have sabs : |s| ≤ 2 / L := by rw [abs_of_pos hs]; exact hsle.trans hg2
  have slope := (th_diff_bounds (T.reg hu) T.hw sign (le_refl j) hsle sabs gabs).2
  rw [hg, show g - s = T.cw j u by dsimp [s]; ring] at slope
  have slopeBound : (1 + H.error.value u) * L * T.cw j u ≤
      (101 / 400) * e / L := by
    calc
      (1 + H.error.value u) * L * T.cw j u ≤ (101 / 100) * L * T.cw j u :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [err]) hL.le) (T.cw_pos j hu).le
      _ = _ := by
        change (101 / 100 : ℝ) * L * (e / (4 * L ^ 2)) = (101 / 400) * e / L
        field_simp
        norm_num
  have arcBound : Real.pi / 2 * (2 * e / L) ≤ (315 / 100) * e / L := by
    rw [show Real.pi / 2 * (2 * e / L) = Real.pi * e / L by ring]
    have piBound : Real.pi ≤ 315 / 100 := by linarith only [hπ₂]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right piBound he.le) hL.le
  refine ⟨lower, ?_⟩
  have budget : (315 / 100) * e / L + (101 / 400) * e / L ≤ (7 / 2) * e / L := by
    rw [← add_div, div_le_div_iff_of_pos_right hL]
    linarith
  change Real.arccos (2 * e / L) - th (D sign j) sign j u s ≤ _ at slope
  change Real.pi / 2 - (7 / 2) * e / L ≤ _
  linarith only [slope, slopeBound, arc, arcBound, budget]

/-- The upper edge of a band still precedes the next collar when the next
good contour has twice its original cosine level and the same collar width.
The phase increment from the rate gap exceeds the enlarged phase deficit. -/
theorem upr_lt_auxiliary_next (hc : BandCompatible H T.S0) (sign : Bool)
    (j : Fin m) (hj : j.val + 1 < m) {u g : ℝ} (hu : T.S0 < u)
    (hg0 : 0 < g) (hg2 : g ≤ 2 / P.rate ⟨j.val + 1, hj⟩ u)
    (hg : th (D sign ⟨j.val + 1, hj⟩) sign ⟨j.val + 1, hj⟩ u g =
      Real.arccos (2 * T.ε ⟨j.val + 1, hj⟩ / P.rate ⟨j.val + 1, hj⟩ u)) :
    T.upr sign j u < g - T.cw ⟨j.val + 1, hj⟩ u := by
  let i : Fin m := ⟨j.val + 1, hj⟩
  have hji : j < i := Nat.lt_succ_self j.val
  let s := g - T.cw i u
  obtain ⟨hs, phaseLower⟩ := T.auxiliary_collar_lower sign i hu hg0 hg2 hg
  have reg := T.reg hu
  have hi := reg.rate_pos' i
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  have uprSmall : T.upr sign j u < 2 / P.rate j u := (T.lroot_spec sign j 3 hu).2.1
  rcases le_or_gt (2 / P.rate j u) s with hlarge | hsmall
  · exact uprSmall.trans_le hlarge
  have hsa : |s| ≤ 2 / P.rate j u := by rw [abs_of_pos hs0]; exact hsmall.le
  have gap := th_gap_close H sign (le_refl j) hji reg.start_lt (in_range reg T.hw hsa)
  rw [abs_of_pos hs0] at gap
  let Δ := P.rate j u - P.rate i u
  have gapLarge : 5 ≤ Δ := by
    have := reg.gap_rate_lower hji
    have := reg.gap_ge hji
    dsimp [Δ]
    linarith
  have advance : s * Δ * (99 / 100) ≤ th (D sign j) sign j u s - th (D sign j) sign i u s := by
    have nonneg := mul_nonneg hs0.le (show 0 ≤ Δ by linarith only [gapLarge])
    have err := mul_le_mul_of_nonneg_right (T.err_le hu) nonneg
    change |th (D sign j) sign j u s - th (D sign j) sign i u s - s * Δ| ≤
      H.error.value u * s * Δ at gap
    nlinarith only [err, (abs_le.mp gap).1]
  have comp : th (D sign i) sign i u s ≤ th (D sign j) sign i u s + s * Δ / 4 :=
    hc sign j hj u hu s hs0.le hsmall.le
  have total : th (D sign i) sign i u s + s * Δ * (74 / 100) ≤ th (D sign j) sign j u s := by
    linarith only [advance, comp]
  have budget : (7 / 2) * T.ε i / P.rate i u < s * Δ * (74 / 100) := by
    calc
      _ < (98 / 100) / P.rate i u * Δ * (74 / 100) := by
        rw [show (98 / 100) / P.rate i u * Δ * (74 / 100) =
          ((98 / 100) * Δ * (74 / 100)) / P.rate i u by ring,
          div_lt_div_iff_of_pos_right hi]
        linarith [gapLarge, (T.hε i).2]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hs (by linarith)) (by norm_num)
  have phasePast : Real.pi / 2 < th (D sign j) sign j u s := by
    change Real.pi / 2 - (7 / 2) * T.ε i / P.rate i u ≤ th (D sign i) sign i u s at phaseLower
    linarith only [phaseLower, total, budget]
  have phaseUpr : th (D sign j) sign j u (T.upr sign j u) < Real.pi / 2 := by
    unfold upr
    rw [(T.lroot_spec sign j 3 hu).2.2]
    exact T.arccos_level_le_pi_div_two hu j 3
  exact (T.th_lt_iff hu sign (le_refl j) (T.abs_lroot_le sign j 3 hu) hsa).mp
    (phaseUpr.trans phasePast)

#print axioms auxiliary_collar_lower
#print axioms upr_lt_auxiliary_next

end Hilbert16.FlagContours.Setup
