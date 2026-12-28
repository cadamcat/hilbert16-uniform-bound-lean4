import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Pointwise
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart2
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Side
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDeriv
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

namespace Setup

variable (T : Setup H)

theorem side_lt_v2 (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.side σ j u < T.upr σ j u := by
  have := (T.side_spec σ j hu).2.1
  have := T.v2_add_sw σ j hu
  have := T.sw_pos j hu
  linarith

theorem InRoom.th_ge {σ : Bool} {j : Fin m} {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) : -(51 / 100) ≤ th (D σ j) σ j u t := by
  rcases lt_or_ge t 0 with ht0 | ht0
  · exact (abs_le.1 (ht.abs_th_of_neg T (le_refl j) hu ht0)).1
  · have := (later_phase (T.reg hu) T.hw σ (le_refl j) (ht.habs T hu) ht0).1; linarith

theorem InRoom.abs_th_le {σ : Bool} {j : Fin m} {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) : |th (D σ j) σ j u t| ≤ Real.pi / 2 := by
  have h1 := ht.th_ge T hu
  have h2 := ht.th_lt T hu
  have h3 := T.arccos_level_le_pi_div_two hu j 3
  rw [abs_le]; constructor <;> linarith [Real.pi_gt_three]

/-- The side barrier is positive strictly below the side. -/
theorem inward_pos (σ : Bool) (j : Fin m) {u t : ℝ} (hu : T.S0 < u) (ht : T.InRoom σ j u t)
    (hts : t < T.side σ j u) :
    0 < ((D σ j).barrier j T.w T.K (atHeight σ u t)).re := by
  have hR := T.reg hu
  have hta := ht.habs T hu
  obtain ⟨hs1, hs2, hs0⟩ := T.side_spec σ j hu
  rcases le_or_gt t (T.lroot σ j 1 u) with h1 | h1
  · -- below the level `ε/(2Λ)`
    have hcos : T.ε j / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u t) := by
      have hlev1 : T.ε j / (2 * P.rate j u) = T.level j 1 u := rfl
      rcases lt_or_ge t 0 with ht0 | ht0
      · have := cos_ge_of_abs_le (ht.abs_th_of_neg T (le_refl j) hu ht0) (by norm_num)
        have := T.level_le hu j 1
        linarith
      · have hθ0 := (later_phase hR T.hw σ (le_refl j) hta ht0).1
        have hθ1 : th (D σ j) σ j u t ≤ Real.arccos (T.level j 1 u) := by
          rw [← (T.lroot_spec σ j 1 hu).2.2]
          exact (T.th_le_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 1 hu)).2 h1
        have hap := Real.arccos_le_pi (T.level j 1 u)
        have := Real.cos_le_cos_of_nonneg_of_le_pi hθ0 hap hθ1
        rw [Real.cos_arccos (by linarith [T.level_pos hu j 1]) (by linarith [T.level_le hu j 1])]
          at this
        rw [hlev1]; exact this
    exact barrier_re_pos hR T.hC T.hP T.hw T.hwt (T.hε j).1 (T.hε j).2 T.hεmin σ j T.hK2 hta hcos
  · -- in the window, by strict decrease
    have hanti := barrier_strictAntiOn hR T.hC T.hP T.hw T.hwt (T.hε j).2 T.hεh (T.ε_pos j).le
      σ j T.hK2 T.hK4 (fun t ht => T.window_props σ j hu ht)
    have := hanti ⟨h1.le, by linarith⟩ ⟨hs1.le, hs2.le⟩ hts
    simp only at this
    rw [hs0] at this; exact this

/-- At and below the side the own real part carries the buffer. -/
theorem below_side_buffer (σ : Bool) (j : Fin m) {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) (hts : t ≤ T.side σ j u) :
    T.w * (∑ i ∈ Finset.univ.filter (j < ·), ((D σ j).scale i (atHeight σ u t)).re) +
        Real.exp (P.referenceLog j u) / (5 * P.referenceLog j u ^ (T.K + 1)) ≤
      ((D σ j).scale j (atHeight σ u t)).re := by
  have hB : 0 ≤ ((D σ j).barrier j T.w T.K (atHeight σ u t)).re := by
    rcases hts.lt_or_eq with h | h
    · exact (T.inward_pos σ j hu ht h).le
    · rw [h, (T.side_spec σ j hu).2.2]
  exact buffer_of_barrier_nonneg (T.reg hu) T.hw σ j T.hK2 T.hK4 (ht.habs T hu)
    (ht.abs_th_le T hu) hB

/-- The fringe starts after `0.98/Λ`. -/
theorem fringe_start (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    (98 / 100) / P.rate j u ≤ T.good σ j u - T.cw j u := by
  have hg := (T.good_bounds σ j hu).1
  have hc := T.cw_small σ j hu
  have hΛ := (T.reg hu).rate_pos' j
  have hg2 := (T.good_bounds σ j hu).2
  have : T.good σ j u / 100 ≤ (2 / 100) / P.rate j u := by
    rw [div_div, le_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right hg2 hΛ
    rw [div_mul_cancel₀ _ hΛ.ne'] at this
    nlinarith
  have h98 : (98 / 100) / P.rate j u = 1 / P.rate j u - (2 / 100) / P.rate j u := by ring
  linarith

/-- The later ratio on the owning fringe. -/
theorem fringe_ratio (σ : Bool) {j i l : Fin m} (hji : j < i) (hil : i < l) {u t : ℝ}
    (hu : T.S0 < u) (ht1 : T.good σ j u - T.cw j u < t) (ht2 : t ≤ T.side σ j u) :
    ((D σ j).scale l (atHeight σ u t)).re ≤
      gapRatio T.C T.Pw (P.referenceLog i u - P.referenceLog l u) *
        ((D σ j).scale i (atHeight σ u t)).re := by
  have hR := T.reg hu
  have hfs := T.fringe_start σ j hu
  have hΛj := hR.rate_pos' j
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) (hfs.trans ht1.le)
  have hside := T.side_lt_v2 σ j hu
  have hup := (T.lroot_spec σ j 3 hu).2.1
  have hta : |t| ≤ 2 / P.rate j u := by
    rw [abs_of_pos ht0]; unfold upr at hside; linarith
  have hr := in_range hR T.hw hta
  have he := T.err_le hu
  have he0 := H.error.nonnegative u
  -- the own phase stays below `π/2`
  have hθj : th (D σ j) σ j u t ≤ Real.pi / 2 := by
    have hlt : t < T.upr σ j u := lt_of_le_of_lt ht2 hside
    have := (T.th_lt_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 3 hu)).2 hlt
    rw [(T.lroot_spec σ j 3 hu).2.2] at this
    linarith [T.arccos_level_le_pi_div_two hu j 3]
  -- lower bound for the cosine of `i`
  have hci := later_cos_lower (c := 98 / 100) he ht0.le (hfs.trans ht1.le) (hR.rate_pos' i).le
    (hR.rate_le hji.le) hθj (th_close H σ hji.le hR.start_lt hr)
    (th_gap_close H σ (le_refl j) hji hR.start_lt hr)
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hci' : (61 / 100) * ((P.rate j u - P.rate i u) / P.rate j u) ≤
      Real.cos (th (D σ j) σ i u t) := by
    refine le_trans ?_ hci
    have hD : 0 ≤ (P.rate j u - P.rate i u) / P.rate j u :=
      div_nonneg (by linarith [hR.rate_le hji.le]) hΛj.le
    have : (61 / 100 : ℝ) ≤ 2 / Real.pi * (98 / 100 * (99 / 100)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]; nlinarith
    nlinarith
  -- upper bound for the cosine of `l`
  have hcl := later_cos_upper he0 (by linarith) hΛj (hR.rate_le hil.le) hta
    (th_gap_close H σ hji.le hil hR.start_lt hr)
  obtain ⟨hθl0, hθl1⟩ := later_phase hR T.hw σ (hji.trans hil).le hta ht0.le
  have hcl0 : 0 ≤ Real.cos (th (D σ j) σ l u t) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  -- real parts
  have hZL : ((D σ j).scale l (atHeight σ u t)).re ≤ Real.exp (P.referenceLog i u) *
      Real.exp (-(P.referenceLog i u - P.referenceLog l u)) * (51 / 50) *
        Real.cos (th (D σ j) σ l u t) := by
    rw [scale_re_eq]
    apply mul_le_mul_of_nonneg_right _ hcl0
    have hρ := (rl_bounds hR T.hw σ (hji.trans hil).le hta).2
    calc Real.exp (rl (D σ j) σ l u t) ≤ Real.exp (P.referenceLog l u + H.error.value u) :=
          Real.exp_le_exp.2 hρ
      _ = Real.exp (P.referenceLog i u) * Real.exp (-(P.referenceLog i u - P.referenceLog l u)) *
          Real.exp (H.error.value u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hci0 : 0 ≤ Real.cos (th (D σ j) σ i u t) := by
    have hD : 0 ≤ (P.rate j u - P.rate i u) / P.rate j u :=
      div_nonneg (by linarith [hR.rate_le hji.le]) hΛj.le
    linarith
  have hZI : Real.exp (P.referenceLog i u) * (49 / 50) * Real.cos (th (D σ j) σ i u t) ≤
      ((D σ j).scale i (atHeight σ u t)).re := by
    rw [scale_re_eq]
    apply mul_le_mul_of_nonneg_right _ hci0
    have hρ := (rl_bounds hR T.hw σ hji.le hta).1
    calc Real.exp (P.referenceLog i u) * (49 / 50)
        ≤ Real.exp (P.referenceLog i u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog i u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ
  have hgap : 5 ≤ P.rate j u - P.rate i u := by
    have := hR.gap_rate_lower hji; have := hR.gap_ge hji; linarith
  have hΔ := hR.gap_rate_upper T.hC T.hP hil
  have hΔ0 : 0 ≤ P.rate i u - P.rate l u := by linarith [hR.rate_lt hil]
  have := ratio_arith (Real.exp_pos _) (Real.exp_pos _).le hΛj hgap hci' hcl hΔ hΔ0 hZL hZI
  unfold gapRatio
  calc ((D σ j).scale l (atHeight σ u t)).re ≤ _ := this
    _ = _ := by ring


end Setup

end Hilbert16.PackageProofs.RetainedContours
