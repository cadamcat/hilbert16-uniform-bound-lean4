import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart3
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

namespace Setup

variable (T : Setup H)

/-- Points of the collar. -/
theorem collar_props (σ : Bool) (j : Fin m) {u t : ℝ} (hu : T.S0 < u)
    (ht : |t - T.good σ j u| < T.cw j u) :
    0 < t ∧ t < T.lroot σ j 1 u ∧ |t| ≤ 2 / P.rate j u ∧
      th (D σ j) σ j u t ≤ Real.pi / 2 ∧
      Real.cos (th (D σ j) σ j u t) ≤ (126 / 100) * T.ε j / P.rate j u := by
  have hR := T.reg hu
  have hfs := T.fringe_start σ j hu
  have hv1 := T.v1_sub_good σ j hu
  have hsw := T.sw_pos j hu
  have hΛ := hR.rate_pos' j
  have ht' := abs_lt.1 ht
  have ht0 : 0 < t := by
    have : 0 < (98 / 100) / P.rate j u := by positivity
    linarith
  have ht1 : t < T.lroot σ j 1 u := by linarith
  have h1lt := (T.lroot_spec σ j 1 hu).2.1
  have hta : |t| ≤ 2 / P.rate j u := by rw [abs_of_pos ht0]; linarith
  have hg := T.good_bounds σ j hu
  have hga : |T.good σ j u| ≤ 2 / P.rate j u := T.abs_lroot_le σ j 0 hu
  have he := T.err_le hu
  -- `|θ(t) - θ(good)| ≤ 1.01 Λ |t - good|`
  have hdiff : |th (D σ j) σ j u t - th (D σ j) σ j u (T.good σ j u)| ≤
      (101 / 100) * P.rate j u * T.cw j u := by
    rcases le_total t (T.good σ j u) with h | h
    · have := th_diff_bounds hR T.hw σ (le_refl j) h hta hga
      rw [abs_sub_comm, abs_of_nonneg (by nlinarith [this.1, H.error.nonnegative u])]
      have hcw : T.good σ j u - t ≤ T.cw j u := by linarith
      have h1 : (1 + H.error.value u) * P.rate j u * (T.good σ j u - t) ≤
          (101 / 100) * P.rate j u * (T.good σ j u - t) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hΛ.le) (by linarith)
      have h2 : (101 / 100) * P.rate j u * (T.good σ j u - t) ≤ (101 / 100) * P.rate j u * T.cw j u :=
        mul_le_mul_of_nonneg_left hcw (by positivity)
      linarith [this.2]
    · have := th_diff_bounds hR T.hw σ (le_refl j) h hga hta
      rw [abs_of_nonneg (by nlinarith [this.1, H.error.nonnegative u])]
      have hcw : t - T.good σ j u ≤ T.cw j u := by linarith
      have h1 : (1 + H.error.value u) * P.rate j u * (t - T.good σ j u) ≤
          (101 / 100) * P.rate j u * (t - T.good σ j u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hΛ.le) (by linarith)
      have h2 : (101 / 100) * P.rate j u * (t - T.good σ j u) ≤ (101 / 100) * P.rate j u * T.cw j u :=
        mul_le_mul_of_nonneg_left hcw (by positivity)
      linarith [this.2]
  have hθg : th (D σ j) σ j u (T.good σ j u) = Real.arccos (T.level j 0 u) :=
    (T.lroot_spec σ j 0 hu).2.2
  have hcosg : Real.cos (th (D σ j) σ j u (T.good σ j u)) = T.ε j / P.rate j u := by
    rw [hθg, Real.cos_arccos (by linarith [T.level_pos hu j 0]) (by linarith [T.level_le hu j 0])]
    rfl
  refine ⟨ht0, ht1, hta, ?_, ?_⟩
  · have := (T.th_lt_iff hu σ (le_refl j) hta (T.abs_lroot_le σ j 3 hu)).2
      (ht1.trans (T.lroot_lt σ j (show (1 : Fin 4) < 3 by decide) hu))
    rw [(T.lroot_spec σ j 3 hu).2.2] at this
    linarith [T.arccos_level_le_pi_div_two hu j 3]
  · have hc := cos_le_cos_add (th (D σ j) σ j u (T.good σ j u)) (th (D σ j) σ j u t)
    rw [hcosg, abs_sub_comm] at hc
    have hcw : (101 / 100) * P.rate j u * T.cw j u = (101 / 400) * T.ε j / P.rate j u := by
      unfold cw; field_simp; ring
    rw [hcw] at hdiff
    have : T.ε j / P.rate j u + (101 / 400) * T.ε j / P.rate j u ≤
        (126 / 100) * T.ε j / P.rate j u := by
      rw [← add_div, div_le_div_iff_of_pos_right hΛ]; nlinarith [T.ε_pos j]
    linarith

/-- The cost of the own scale on the collar. -/
theorem good_cost (σ : Bool) (j : Fin m) {u t : ℝ} (hu : T.S0 < u)
    (ht : |t - T.good σ j u| < T.cw j u) :
    ((D σ j).scale j (atHeight σ u t)).re ≤ T.Cg * T.ε j * P.joinCost j u := by
  obtain ⟨ht0, -, hta, hθ, hcos⟩ := T.collar_props σ j hu ht
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  rw [scale_re_eq, FreePath.joinCost, FreePath.scale]
  have hρ := (rl_bounds hR T.hw σ (le_refl j) hta).2
  have hexp : Real.exp (rl (D σ j) σ j u t) ≤ Real.exp (P.referenceLog j u) * (51 / 50) := by
    calc Real.exp (rl (D σ j) σ j u t) ≤ Real.exp (P.referenceLog j u + H.error.value u) :=
          Real.exp_le_exp.2 hρ
      _ = Real.exp (P.referenceLog j u) * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR) (Real.exp_pos _).le
  have hCg := T.Cg_ge.1
  have hε := T.ε_pos j
  rcases le_or_gt 0 (Real.cos (th (D σ j) σ j u t)) with hc0 | hc0
  · calc Real.exp (rl (D σ j) σ j u t) * Real.cos (th (D σ j) σ j u t)
        ≤ Real.exp (P.referenceLog j u) * (51 / 50) * ((126 / 100) * T.ε j / P.rate j u) :=
          mul_le_mul hexp hcos hc0 (by positivity)
      _ ≤ T.Cg * T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) := by
          rw [show Real.exp (P.referenceLog j u) * (51 / 50) * ((126 / 100) * T.ε j / P.rate j u) =
            ((51 / 50) * (126 / 100)) * T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) by
              field_simp]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ hε.le
          linarith
  · have : Real.exp (rl (D σ j) σ j u t) * Real.cos (th (D σ j) σ j u t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hc0.le
    exact this.trans (by positivity)

/-- The later scales on the collar cost little against the join cost. -/
theorem join_cost (σ : Bool) {j i : Fin m} (hji : j < i) {u t : ℝ} (hu : T.S0 < u)
    (ht : |t - T.good σ j u| < T.cw j u) :
    |((D σ j).scale i (atHeight σ u t)).re| ≤
      gapRatio T.C T.Pw (P.referenceLog j u - P.referenceLog i u) * P.joinCost j u := by
  obtain ⟨ht0, -, hta, hθ, hcos⟩ := T.collar_props σ j hu ht
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  have hθ0 := (later_phase hR T.hw σ (le_refl j) hta ht0.le).1
  have hcj0 : 0 ≤ Real.cos (th (D σ j) σ j u t) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) hθ
  have hup := later_re_upper hR T.hw σ hji hta hcj0
  have hnn := later_re_nonneg hR T.hw σ hji.le hta ht0.le hθ
  have hexp : Real.exp (P.referenceLog i u + H.error.value u) ≤
      Real.exp (P.referenceLog j u) * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
        (51 / 50) := by
    calc Real.exp (P.referenceLog i u + H.error.value u)
        = Real.exp (P.referenceLog j u) * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
          Real.exp (H.error.value u) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR)
          (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hD : 0 ≤ Real.cos (th (D σ j) σ j u t) + 4 * (P.rate j u - P.rate i u) / P.rate j u := by
    have := hR.rate_le hji.le
    have : 0 ≤ 4 * (P.rate j u - P.rate i u) / P.rate j u := div_nonneg (by linarith) hΛ.le
    linarith
  have hZ := hup.trans (mul_le_mul_of_nonneg_right hexp hD)
  have hΛu := hR.gap_rate_upper T.hC T.hP hji
  have hΛ0 : 0 ≤ P.rate j u - P.rate i u := by linarith [hR.rate_le hji.le]
  have := join_arith (Real.exp_pos _) (Real.exp_pos _).le hΛ
    (hR.join_le_gap_rate T.hC T.hP T.hwt (T.hε j).2 hji) hcos hΛu hΛ0 hnn hZ
  rw [FreePath.joinCost, FreePath.scale]
  unfold gapRatio
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The good contour: its defining equation and phase. -/
theorem good_eq (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    Real.cos (((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im) =
        T.ε j / P.rate j u ∧
      0 < lateralSign σ * ((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im ∧
      lateralSign σ * ((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im < Real.pi / 2 := by
  have hθ := (T.lroot_spec σ j 0 hu).2.2
  have hth : lateralSign σ * ((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im =
      Real.arccos (T.level j 0 u) := hθ
  have hpos := T.level_pos hu j 0
  have hle := T.level_le hu j 0
  refine ⟨?_, ?_, ?_⟩
  · have him : ((D σ j).logarithm j (atHeight σ u (T.good σ j u))).im =
        lateralSign σ * Real.arccos (T.level j 0 u) := by
      rw [← hth, ← mul_assoc, lateralSign_sq, one_mul]
    rw [him]
    have : Real.cos (lateralSign σ * Real.arccos (T.level j 0 u)) =
        Real.cos (Real.arccos (T.level j 0 u)) := by
      cases σ <;> simp [lateralSign, Real.cos_neg]
    rw [this, Real.cos_arccos (by linarith) (by linarith)]
    rfl
  · rw [hth]; exact Real.arccos_pos.2 (by linarith)
  · rw [hth]; exact Real.arccos_lt_pi_div_two.2 hpos


end Setup

end Hilbert16.PackageProofs.RetainedContours
