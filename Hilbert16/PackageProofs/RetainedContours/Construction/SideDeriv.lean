import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Pointwise
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.SideDerivPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

/-- Arithmetic core of the later-term derivative bound. -/
theorem later_deriv_arith {w X Λ E c sn dre sim eG Cg gr M : ℝ} (hw : 0 ≤ w) (hΛ : 0 < Λ)
    (hX : 0 < X) (hc0 : 0 ≤ c) (hc : c ≤ (1 + 4 * Cg) / Λ) (hs0 : 0 ≤ sn) (hs1 : sn ≤ 1)
    (hsim0 : 0 ≤ sim) (hsim : sim ≤ Λ * (101 / 100)) (hdre : -(Λ ^ 2 / 1000) ≤ dre)
    (hE0 : 0 ≤ E) (hE : E ≤ X * eG * (51 / 50)) (hCg : 0 ≤ Cg) (heG : 0 ≤ eG)
    (hgr : eG * (1 + 4 * Cg) = gr / 2) (hM : 1 ≤ M) (hQ : w * gr ≤ 1 / (200 * M)) :
    -(X * Λ) / (300 * M) ≤ w * (E * (c * dre - sn * sim)) := by
  set Z := (1 + 4 * Cg) * Λ with hZ
  have hZ0 : Λ ≤ Z := le_mul_of_one_le_left hΛ.le (by linarith)
  have h1 : -(c * (Λ ^ 2 / 1000)) ≤ c * dre := by
    have := mul_le_mul_of_nonneg_left hdre hc0; rw [mul_neg] at this; exact this
  have h2 : sn * sim ≤ Λ * (101 / 100) := by
    calc sn * sim ≤ 1 * (Λ * (101 / 100)) := mul_le_mul hs1 hsim hsim0 (by norm_num)
      _ = Λ * (101 / 100) := one_mul _
  have h3 : c * (Λ ^ 2 / 1000) ≤ Z / 1000 := by
    calc c * (Λ ^ 2 / 1000) ≤ (1 + 4 * Cg) / Λ * (Λ ^ 2 / 1000) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = Z / 1000 := by rw [hZ]; field_simp
  have hin : -(Z * (102 / 100)) ≤ c * dre - sn * sim := by linarith
  have hZ1 : 0 ≤ Z * (102 / 100) := by linarith
  have hprod : -(X * eG * (51 / 50) * (Z * (102 / 100))) ≤ E * (c * dre - sn * sim) := by
    have h4 := mul_le_mul_of_nonneg_right hE hZ1
    have h5 := mul_le_mul_of_nonneg_left hin hE0
    rw [mul_neg] at h5
    linarith
  have heq : X * eG * (51 / 50) * (Z * (102 / 100)) =
      X * Λ * ((51 / 50) * (102 / 100) / 2) * gr := by
    have hg2 : gr = 2 * (eG * (1 + 4 * Cg)) := by linarith
    rw [hZ, hg2]; ring
  have hXΛ : 0 ≤ X * Λ * ((51 / 50) * (102 / 100) / 2) := by positivity
  have hfin : w * (X * eG * (51 / 50) * (Z * (102 / 100))) ≤ X * Λ / (300 * M) := by
    rw [heq]
    calc w * (X * Λ * ((51 / 50) * (102 / 100) / 2) * gr)
        = X * Λ * ((51 / 50) * (102 / 100) / 2) * (w * gr) := by ring
      _ ≤ X * Λ * ((51 / 50) * (102 / 100) / 2) * (1 / (200 * M)) :=
          mul_le_mul_of_nonneg_left hQ hXΛ
      _ ≤ X * Λ / (300 * M) := by
          rw [show X * Λ * ((51 / 50) * (102 / 100) / 2) * (1 / (200 * M)) =
            X * Λ * ((51 / 50) * (102 / 100) / 2 / 200) / M by field_simp,
            show X * Λ / (300 * M) = X * Λ * (1 / 300) / M by field_simp]
          apply div_le_div_of_nonneg_right _ (by linarith)
          apply mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have h6 := mul_le_mul_of_nonneg_left hprod hw
  rw [mul_neg] at h6
  have : -(X * Λ) / (300 * M) = -(X * Λ / (300 * M)) := by ring
  rw [this]
  linarith

/-- The ratio of a later scale pays the join of the request as well. -/
theorem later_ratio_arith {w M eG Cg ε εmin : ℝ} (hw : 0 ≤ w) (hM : 1 ≤ M) (heG : 0 ≤ eG) (positive : 0 < εmin)
    (hεh : εmin ≤ 1 / 2) (hε : 4 * ε * εmin ≤ 1) (join : 4 * ε ≤ Cg)
    (hQ : 100 * M * w * (2 * eG * (1 + 4 * Cg)) ≤ εmin) :
    w * (2 * eG * (1 + 4 * (Cg + max 0 ((ε / 2 - 1) / 4)))) ≤ 1 / (200 * M) := by
  rw [le_div_iff₀ (by linarith)]
  have weight0 : 0 ≤ 100 * M * w * (2 * eG) := by positivity
  rcases le_total ε 2 with small | large
  · have none : max 0 ((ε / 2 - 1) / 4) = 0 := max_eq_left (by linarith)
    rw [none, add_zero]
    calc w * (2 * eG * (1 + 4 * Cg)) * (200 * M) = 2 * (100 * M * w * (2 * eG * (1 + 4 * Cg))) := by ring
      _ ≤ 1 := by linarith only [hQ, hεh]
  · have some : max 0 ((ε / 2 - 1) / 4) = (ε / 2 - 1) / 4 := max_eq_right (by linarith)
    rw [some]
    have least : εmin ≤ 1 / 8 := by
      have := mul_le_mul_of_nonneg_right large positive.le
      linarith
    have twice : 1 + 4 * (Cg + (ε / 2 - 1) / 4) ≤ 2 * (1 + 4 * Cg) := by linarith
    calc w * (2 * eG * (1 + 4 * (Cg + (ε / 2 - 1) / 4))) * (200 * M) =
          2 * (100 * M * w * (2 * eG) * (1 + 4 * (Cg + (ε / 2 - 1) / 4))) := by ring
      _ ≤ 2 * (100 * M * w * (2 * eG) * (2 * (1 + 4 * Cg))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left twice weight0) zero_le_two
      _ = 4 * (100 * M * w * (2 * eG * (1 + 4 * Cg))) := by ring
      _ ≤ 1 := by linarith only [hQ, least]

/-- A later term of the derivative is small against the own term. -/
theorem later_deriv_ge (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : 4 * ε * εmin ≤ 1)
    (hεh : εmin ≤ 1 / 2) (hε0 : 0 ≤ ε) (σ : Bool) {j i : Fin m} (hji : j < i) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s) (hθ : th (D σ j) σ j u s ≤ Real.pi / 2)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ ε / (2 * P.rate j u)) :
    -(Real.exp (P.referenceLog j u) * P.rate j u) / (300 * m) ≤
      w * (Complex.exp (lg (D σ j) σ i u s) * dlg (D σ j) σ i u s).re := by
  rw [re_exp_mul]
  have hΛ := hR.rate_pos' j
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos j
  obtain ⟨hθ0, hθ1⟩ := later_phase hR hw σ hji.le hs hs0
  have hc0 : 0 ≤ Real.cos (th (D σ j) σ i u s) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
  have hsin0 : 0 ≤ Real.sin (th (D σ j) σ i u s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hspeed := abs_le.1 (signed_im_dlg_close hR hw σ hji.le hs)
  have he := hR.err
  have he0 := H.error.nonnegative u
  have hΛi : P.rate i u ≤ P.rate j u := hR.rate_le hji.le
  have hΛi0 := hR.rate_pos' i
  have hei : H.error.value u * P.rate i u ≤ P.rate i u / 100 := by
    have := mul_le_mul_of_nonneg_right he hΛi0.le; linarith only [this]
  have hsp : lateralSign σ * (dlg (D σ j) σ i u s).im ≤ P.rate j u * (101 / 100) := by
    linarith only [hspeed.2, hei, hΛi]
  have hsp0 : 0 ≤ lateralSign σ * (dlg (D σ j) σ i u s).im := by
    linarith only [hspeed.1, hei, hΛi0]
  have hM := norm_dlg_le hR hC hP hw σ hji.le hs
  have hM2 := M_le hR hC hwt hεh i
  have hsq := rate_sq_ge hR j
  have hfij : P.referenceLog i u ≤ P.referenceLog j u := hR.ref_le hji.le
  have hfi := hR.f_ge i
  have hfsq : P.referenceLog i u ^ 2 ≤ P.referenceLog j u ^ 2 := by nlinarith
  have hdre : -(P.rate j u ^ 2 / 1000) ≤ (dlg (D σ j) σ i u s).re := by
    have := Complex.abs_re_le_norm (dlg (D σ j) σ i u s)
    have := neg_abs_le (dlg (D σ j) σ i u s).re
    linarith
  have hcu := later_cos_upper he0 (by linarith) hΛ hΛi hs
    (th_gap_close H σ (le_refl j) hji hR.start_lt (in_range hR hw hs))
  have hgu := hR.gap_rate_upper hC hP hji
  have hG10 := hR.gap_ge hji
  have hpl := one_le_plg (Pw := Pw)
    (show (1 : ℝ) ≤ P.referenceLog j u - P.referenceLog i u by linarith)
  have hgl := hR.gap_rate_lower hji
  have hCG : 0 ≤ C * (P.referenceLog j u - P.referenceLog i u) *
      plg Pw (P.referenceLog j u - P.referenceLog i u) := by nlinarith
  have join := hR.join_le_gap_rate hC hP hwt hε2 hji
  -- the join adds to the gap of the rates when it is large
  set Cg := C * (P.referenceLog j u - P.referenceLog i u) * plg Pw (P.referenceLog j u - P.referenceLog i u) with hCg
  let extra := max 0 ((ε / 2 - 1) / 4)
  have extra0 : 0 ≤ extra := le_max_left _ _
  have extra1 : (ε / 2 - 1) / 4 ≤ extra := le_max_right _ _
  have hcos' : Real.cos (th (D σ j) σ i u s) ≤ (1 + 4 * (Cg + extra)) / P.rate j u := by
    have h1 : 4 * (P.rate j u - P.rate i u) / P.rate j u ≤ 4 * (C * (P.referenceLog j u -
        P.referenceLog i u) * plg Pw (P.referenceLog j u - P.referenceLog i u)) / P.rate j u :=
      div_le_div_of_nonneg_right (by linarith) hΛ.le
    have h2 : ε / (2 * P.rate j u) ≤ (1 + 4 * extra) / P.rate j u := by
      rw [show ε / (2 * P.rate j u) = (ε / 2) / P.rate j u by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hΛ.le
    rw [show 1 + 4 * (Cg + extra) = (1 + 4 * extra) + 4 * Cg by ring, add_div]
    linarith
  have hρ := (rl_bounds hR hw σ hji.le hs).2
  have hexp : Real.exp (rl (D σ j) σ i u s) ≤ Real.exp (P.referenceLog j u) *
      Real.exp (-(P.referenceLog j u - P.referenceLog i u)) * (51 / 50) := by
    calc Real.exp (rl (D σ j) σ i u s) ≤ Real.exp (P.referenceLog i u + H.error.value u) :=
          Real.exp_le_exp.2 hρ
      _ = Real.exp (P.referenceLog j u) * Real.exp (-(P.referenceLog j u - P.referenceLog i u)) *
          Real.exp (H.error.value u) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR)
            (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  have hQ := (hR.gap j i hji).2
  set eG := Real.exp (-(P.referenceLog j u - P.referenceLog i u)) with heG
  have eG0 : 0 ≤ eG := (Real.exp_pos _).le
  have ratio : gapRatio C Pw (P.referenceLog j u - P.referenceLog i u) = 2 * eG * (1 + 4 * Cg) := by
    unfold gapRatio
    rw [hCg, heG]
    ring
  rw [ratio] at hQ
  have hQ' : w * (2 * eG * (1 + 4 * (Cg + extra))) ≤ 1 / (200 * m) :=
    later_ratio_arith (by linarith) hm eG0 (hR.εmin_pos hC hP hwt j) hεh hε2 join hQ
  exact later_deriv_arith (by linarith) hΛ (Real.exp_pos _) hc0 hcos' hsin0
    (Real.sin_le_one _) hsp0 hsp hdre (Real.exp_pos _).le hexp (add_nonneg hCG extra0) (Real.exp_pos _).le
    (by ring) hm hQ'

/-- The margin term of the derivative is negligible. -/
theorem margin_deriv_le (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) (hεh : εmin ≤ 1 / 2)
    (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) (hK4 : K ≤ 4) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u) :
    |(margin (D σ j) j K (atHeight σ u s) * dlg (D σ j) σ j u s *
      (1 - (K : ℂ) / lg (D σ j) σ j u s)).re| ≤
        Real.exp (P.referenceLog j u) * P.rate j u / 1000 := by
  have hn := norm_margin hR hw σ j hK2 hs
  have hM := norm_dlg_le hR hC hP hw σ (le_refl j) hs
  have hM2 := M_le hR hC hwt hεh j
  have hρ := rl_ge hR hw σ j hs
  obtain ⟨hρ1, hρ2⟩ := rl_bounds hR hw σ (le_refl j) hs
  have hf := hR.f_ge j
  have he := hR.err
  have hΛ50 : 50 ≤ P.rate j u := by have := hR.rate_lower j; linarith
  set L := lg (D σ j) σ j u s with hL
  have hLre : L.re = rl (D σ j) σ j u s := rfl
  have hLn : 99 ≤ ‖L‖ := le_trans (by rw [← hLre] at hρ; exact hρ) (Complex.re_le_norm L)
  have hK : ‖1 - (K : ℂ) / L‖ ≤ 21 / 20 := by
    calc ‖1 - (K : ℂ) / L‖ ≤ ‖(1 : ℂ)‖ + ‖(K : ℂ) / L‖ := norm_sub_le _ _
      _ = 1 + K / ‖L‖ := by
          rw [norm_one, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ ≤ 21 / 20 := by
          have : K / ‖L‖ ≤ 4 / 99 := div_le_div₀ (by norm_num) hK4 (by norm_num) hLn
          linarith
  set ρ := rl (D σ j) σ j u s
  set f := P.referenceLog j u
  have hexp : Real.exp ρ ≤ Real.exp f * (51 / 50) := by
    calc Real.exp ρ ≤ Real.exp (f + H.error.value u) := Real.exp_le_exp.2 hρ2
      _ = Real.exp f * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR) (Real.exp_pos _).le
  have hρf : f * (99 / 100) ≤ ρ := by linarith
  have hρsq : (f * (99 / 100)) ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (by positivity) hρf 2
  have hX := Real.exp_pos f
  have h1 : ‖margin (D σ j) j K (atHeight σ u s) * dlg (D σ j) σ j u s * (1 - (K : ℂ) / L)‖ ≤
      Real.exp ρ / ρ ^ 2 * (f ^ 2 / 4000) * (21 / 20) := by
    rw [norm_mul, norm_mul]
    apply mul_le_mul (mul_le_mul hn (hM.trans hM2) (norm_nonneg _) (by positivity)) hK
      (norm_nonneg _) (by positivity)
  have h2 : Real.exp ρ / ρ ^ 2 * (f ^ 2 / 4000) * (21 / 20) ≤ Real.exp f / 3000 := by
    have hρ0 : 0 < ρ ^ 2 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hρ0 (by norm_num)]
    have := mul_le_mul hexp (le_refl (f ^ 2 / 4000 * (21 / 20))) (by positivity) (by positivity)
    have h3 : Real.exp f * (51 / 50) * (f ^ 2 / 4000 * (21 / 20)) * 3000 ≤
        Real.exp f * ((f * (99 / 100)) ^ 2) := by
      have : (51 / 50 : ℝ) * (1 / 4000 * (21 / 20)) * 3000 ≤ (99 / 100) ^ 2 := by norm_num
      have hf2 : 0 ≤ Real.exp f * f ^ 2 := by positivity
      calc Real.exp f * (51 / 50) * (f ^ 2 / 4000 * (21 / 20)) * 3000
          = Real.exp f * f ^ 2 * ((51 / 50 : ℝ) * (1 / 4000 * (21 / 20)) * 3000) := by ring
        _ ≤ Real.exp f * f ^ 2 * ((99 / 100) ^ 2) := mul_le_mul_of_nonneg_left this hf2
        _ = Real.exp f * ((f * (99 / 100)) ^ 2) := by ring
    have h4 : Real.exp f * ((f * (99 / 100)) ^ 2) ≤ Real.exp f * ρ ^ 2 :=
      mul_le_mul_of_nonneg_left hρsq hX.le
    calc Real.exp ρ * (f ^ 2 / 4000) * (21 / 20) * 3000
        = Real.exp ρ * (f ^ 2 / 4000 * (21 / 20)) * 3000 := by ring
      _ ≤ Real.exp f * (51 / 50) * (f ^ 2 / 4000 * (21 / 20)) * 3000 := by
          apply mul_le_mul_of_nonneg_right this (by norm_num)
      _ ≤ Real.exp f * ρ ^ 2 := h3.trans h4
  have h3 : Real.exp f / 3000 ≤ Real.exp f * P.rate j u / 1000 := by
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  exact (Complex.abs_re_le_norm _).trans (h1.trans (h2.trans h3))

/-- The side barrier is strictly decreasing near the vertical direction. -/
theorem barrier_deriv_neg (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : 4 * ε * εmin ≤ 1)
    (hεh : εmin ≤ 1 / 2) (hε0 : 0 ≤ ε) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s)
    (hθ : th (D σ j) σ j u s ≤ Real.pi / 2)
    (hcos : Real.cos (th (D σ j) σ j u s) ≤ ε / (2 * P.rate j u)) :
    ∃ d, HasDerivAt (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re) d s ∧ d < 0 := by
  have hr := in_range hR hw hs
  have hmem := mem_det H σ j hR.start_lt hr
  have hslit : lg (D σ j) σ j u s ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have := rl_ge hR hw σ j hs; rw [rl] at this; linarith
  refine ⟨_, barrier_hasDerivAt (D σ j) σ j w K hmem hslit, ?_⟩
  have hown := own_deriv_le hR hC hP hw hwt hε2 hεh σ j hs hs0 hθ hε0 hcos
  have hmar := abs_le.1 (margin_deriv_le hR hC hP hw hwt hεh σ j hK2 hK4 hs)
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  set X := Real.exp (P.referenceLog j u) * P.rate j u with hX
  have hX0 : 0 < X := by rw [hX]; exact mul_pos (Real.exp_pos _) (hR.rate_pos' j)
  have hsum : -(X / 300) ≤ w * ∑ i ∈ Finset.univ.filter (j < ·),
      (Complex.exp (lg (D σ j) σ i u s) * dlg (D σ j) σ i u s).re := by
    rw [Finset.mul_sum]
    calc -(X / 300) ≤ ((Finset.univ.filter (j < ·)).card : ℝ) * (-X / (300 * m)) := by
          have hc := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
          rw [Finset.card_univ, Fintype.card_fin] at hc
          have hc' : ((Finset.univ.filter (j < ·)).card : ℝ) ≤ m := by exact_mod_cast hc
          have : -X / (300 * m) ≤ 0 := by
            apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
          calc -(X / 300) = (m : ℝ) * (-X / (300 * m)) := by field_simp
            _ ≤ _ := mul_le_mul_of_nonpos_right hc' this
      _ = ∑ _i ∈ Finset.univ.filter (j < ·), -X / (300 * m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro i hi
          have := later_deriv_ge hR hC hP hw hwt hε2 hεh hε0 σ (Finset.mem_filter.1 hi).2 hs hs0
            hθ hcos
          rwa [← hX] at this
  linarith

/-- Strict decrease of the barrier on a window near the vertical direction. -/
theorem barrier_strictAntiOn (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε2 : 4 * ε * εmin ≤ 1)
    (hεh : εmin ≤ 1 / 2) (hε0 : 0 ≤ ε) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K)
    (hK4 : K ≤ 4) {a b : ℝ} (hwin : ∀ t ∈ Set.Icc a b, |t| ≤ 2 / P.rate j u ∧ 0 ≤ t ∧
      th (D σ j) σ j u t ≤ Real.pi / 2 ∧
      Real.cos (th (D σ j) σ j u t) ≤ ε / (2 * P.rate j u)) :
    StrictAntiOn (fun t => ((D σ j).barrier j w K (atHeight σ u t)).re) (Set.Icc a b) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc a b)
  · intro t ht
    obtain ⟨h1, h2, h3, h4⟩ := hwin t ht
    obtain ⟨d, hd, _⟩ := barrier_deriv_neg hR hC hP hw hwt hε2 hεh hε0 σ j hK2 hK4 h1 h2 h3 h4
    exact hd.continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    obtain ⟨h1, h2, h3, h4⟩ := hwin t (Set.Ioo_subset_Icc_self ht)
    obtain ⟨d, hd, hneg⟩ := barrier_deriv_neg hR hC hP hw hwt hε2 hεh hε0 σ j hK2 hK4 h1 h2 h3 h4
    rw [hd.deriv]; exact hneg

end Hilbert16.PackageProofs.RetainedContours
