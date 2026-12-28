import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Pointwise
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart3
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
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

/-- The later ratio stays controlled between the start of the owning
fringe and the upper phase level. Source `02-flags.tex:636–697` and
`04-calculus.tex:795–812`. -/
theorem fringe_ratio_before_upper (σ : Bool) {j i l : Fin m} (hji : j < i) (hil : i < l) {u t : ℝ}
    (hu : T.S0 < u) (ht1 : T.good σ j u - T.cw j u < t) (ht2 : t < T.upr σ j u) :
    ((D σ j).scale l (atHeight σ u t)).re ≤
      gapRatio T.C T.Pw (P.referenceLog i u - P.referenceLog l u) *
        ((D σ j).scale i (atHeight σ u t)).re := by
  have hR := T.reg hu
  have hfs := T.fringe_start σ j hu
  have hΛj := hR.rate_pos' j
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) (hfs.trans ht1.le)
  have hup := (T.lroot_spec σ j 3 hu).2.1
  have hta : |t| ≤ 2 / P.rate j u := by
    rw [abs_of_pos ht0]
    exact ht2.le.trans hup.le
  have hr := in_range hR T.hw hta
  have he := T.err_le hu
  have he0 := H.error.nonnegative u
  -- the own phase stays below `π/2`
  have hθj : th (D σ j) σ j u t ≤ Real.pi / 2 := by
    have := (T.th_lt_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 3 hu)).2 ht2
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

#print axioms fringe_ratio_before_upper

end Setup

end Hilbert16.PackageProofs.RetainedContours
