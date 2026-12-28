import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.PhaseRoot
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Room
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
/-!
# Estimates in one working room

Positions of the collar, the side and the upper boundary relative to the
good contour, and the real-part estimates on the collar, the owning fringe and
the whole room.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

/-- The phase moves at speed `Λ(1 ± e)` across the broad range. -/
theorem th_diff_bounds (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j ≤ i) {a b : ℝ} (hab : a ≤ b) (ha : |a| ≤ 2 / P.rate j u)
    (hb : |b| ≤ 2 / P.rate j u) :
    (1 - H.error.value u) * P.rate i u * (b - a) ≤ th (D σ j) σ i u b - th (D σ j) σ i u a ∧
      th (D σ j) σ i u b - th (D σ j) σ i u a ≤ (1 + H.error.value u) * P.rate i u * (b - a) := by
  rcases hab.lt_or_eq with hab | hab
  · have hin : ∀ t ∈ Icc a b, |t| ≤ 2 / P.rate j u := fun t ht =>
      (abs_le_max_abs_abs ht.1 ht.2).trans (max_le ha hb)
    have hmem : ∀ t ∈ Icc a b, atHeight σ u t ∈ (D σ j).domain := fun t ht =>
      mem_det H σ j hR.start_lt (in_range hR hw (hin t ht))
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (th (D σ j) σ i u)
      (fun t => fderiv ℝ (fun w => ((D σ j).logarithm i w).im) (atHeight σ u t) Complex.I) hab
      (fun t ht => (th_hasDerivAt (D σ j) σ i (hmem t ht)).continuousAt.continuousWithinAt)
      (fun t ht => th_hasDerivAt (D σ j) σ i (hmem t (Ioo_subset_Icc_self ht)))
    have hsp := H.angular_speed σ j i _ hji
      ((mem_angularRange_atHeight σ).2 ⟨hR.start_lt, in_range hR hw (hin c (Ioo_subset_Icc_self hc))⟩)
    rw [atHeight_re, hceq] at hsp
    have hba : 0 < b - a := sub_pos.2 hab
    have h := abs_le.1 hsp
    rw [div_sub' hba.ne', abs_div, abs_of_pos hba, div_le_iff₀ hba] at hsp
    have h2 := abs_le.1 hsp
    constructor <;> nlinarith [h2.1, h2.2]
  · subst hab; simp

/-- Arithmetic of the later ratio on the owning fringe. -/
theorem ratio_arith {X eH ZL ZI cl ci Δ Λj Λi Cc : ℝ} (hX : 0 < X) (heH : 0 ≤ eH)
    (hΛj : 0 < Λj) (hgap : 5 ≤ Λj - Λi) (hci : (61 / 100) * ((Λj - Λi) / Λj) ≤ ci)
    (hcl : cl ≤ ci + 4 * Δ / Λj) (hΔ : Δ ≤ Cc) (hΔ0 : 0 ≤ Δ)
    (hZL : ZL ≤ X * eH * (51 / 50) * cl) (hZI : X * (49 / 50) * ci ≤ ZI) :
    ZL ≤ 2 * eH * (1 + 4 * Cc) * ZI := by
  have hD : 0 < (Λj - Λi) / Λj := div_pos (by linarith) hΛj
  have hci0 : 0 < ci := lt_of_lt_of_le (by positivity) hci
  -- `4Δ/Λj ≤ (4Δ/5) · D ≤ 1.32 Δ ci`
  have h1 : 4 * Δ / Λj ≤ (4 * Δ / 5) * ((Λj - Λi) / Λj) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hΛj]
    nlinarith
  have h2 : (4 * Δ / 5) * ((Λj - Λi) / Λj) ≤ (4 * Δ / 5) * (ci / (61 / 100)) :=
    mul_le_mul_of_nonneg_left (by rw [le_div_iff₀ (by norm_num)]; linarith) (by positivity)
  have h3 : cl ≤ ci * (1 + (400 / 305) * Δ) := by
    have : (4 * Δ / 5) * (ci / (61 / 100)) = ci * ((400 / 305) * Δ) := by ring
    nlinarith
  have hcc : ci * (1 + (400 / 305) * Δ) ≤ ci * (1 + 4 * Cc) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hci0.le
  have hXe : 0 ≤ X * eH * (51 / 50) := by positivity
  have h4 : ZL ≤ X * eH * (51 / 50) * (ci * (1 + 4 * Cc)) :=
    hZL.trans (mul_le_mul_of_nonneg_left (h3.trans hcc) hXe)
  have hC0 : 0 ≤ 1 + 4 * Cc := by linarith
  have h5 : X * eH * (51 / 50) * (ci * (1 + 4 * Cc)) ≤ 2 * eH * (1 + 4 * Cc) * ZI := by
    have := mul_le_mul_of_nonneg_left hZI (show (0 : ℝ) ≤ 2 * eH * (1 + 4 * Cc) by positivity)
    nlinarith [mul_nonneg (mul_nonneg hX.le heH) (mul_nonneg hci0.le hC0)]
  linarith

/-- Arithmetic of the later join cost on the collar. -/
theorem join_arith {X eG ZI cj Λj Λi Cc ε : ℝ} (hX : 0 < X) (heG : 0 ≤ eG) (hΛj : 0 < Λj)
    (hε : 4 * ε ≤ Cc) (hcj : cj ≤ (126 / 100) * ε / Λj) (hΛ : Λj - Λi ≤ Cc) (hΛ0 : 0 ≤ Λj - Λi)
    (hZ0 : 0 ≤ ZI) (hZ : ZI ≤ X * eG * (51 / 50) * (cj + 4 * (Λj - Λi) / Λj)) :
    |ZI| ≤ 2 * eG * (1 + 4 * Cc) * (X / Λj) := by
  rw [abs_of_nonneg hZ0]
  have h1 : cj + 4 * (Λj - Λi) / Λj ≤ ((126 / 100) * ε + 4 * Cc) / Λj := by
    rw [add_div]
    have : 4 * (Λj - Λi) / Λj ≤ 4 * Cc / Λj := div_le_div_of_nonneg_right (by linarith) hΛj.le
    linarith
  have hXe : 0 ≤ X * eG * (51 / 50) := by positivity
  have h2 := hZ.trans (mul_le_mul_of_nonneg_left h1 hXe)
  have h3 : X * eG * (51 / 50) * (((126 / 100) * ε + 4 * Cc) / Λj) ≤
      2 * eG * (1 + 4 * Cc) * (X / Λj) := by
    have hCc : 0 ≤ Cc := le_trans hΛ0 hΛ
    have e1 : X * eG * (51 / 50) * (((126 / 100) * ε + 4 * Cc) / Λj) =
        (X * eG * ((51 / 50) * ((126 / 100) * ε + 4 * Cc))) / Λj := by ring
    have e2 : 2 * eG * (1 + 4 * Cc) * (X / Λj) = (X * eG * (2 * (1 + 4 * Cc))) / Λj := by ring
    rw [e1, e2]
    apply div_le_div_of_nonneg_right _ hΛj.le
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hX.le heG)
    nlinarith
  linarith

namespace Setup

variable (T : Setup H)

/-- The good contour, the side curve and the upper boundary. -/
def good (σ : Bool) (j : Fin m) : ℝ → ℝ := T.lroot σ j 0
def upr (σ : Bool) (j : Fin m) : ℝ → ℝ := T.lroot σ j 3
def side (σ : Bool) (j : Fin m) : ℝ → ℝ := (T.exists_side σ j).choose

/-- The geometry constant. -/
def Cg : ℝ := T.C + width + 100

/-- Collar and side widths. -/
def cw (j : Fin m) (u : ℝ) : ℝ := T.ε j / (4 * P.rate j u ^ 2)
def sw (j : Fin m) (u : ℝ) : ℝ := 1 / (T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8)

theorem Cg_ge : 100 ≤ T.Cg ∧ T.C ≤ T.Cg ∧ width ≤ T.Cg := by
  have hC0 : 0 < T.C := lt_of_lt_of_le H.constant_positive T.hC
  have := T.hw
  unfold Cg; constructor <;> [linarith; constructor <;> linarith]

theorem side_spec (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.lroot σ j 1 u < T.side σ j u ∧ T.side σ j u < T.lroot σ j 2 u ∧
      ((D σ j).barrier j T.w T.K (atHeight σ u (T.side σ j u))).re = 0 :=
  (T.exists_side σ j).choose_spec.2 u hu

theorem side_cont (σ : Bool) (j : Fin m) : ContinuousOn (T.side σ j) (Ioi T.S0) :=
  (T.exists_side σ j).choose_spec.1

theorem err_le {u : ℝ} (hu : T.S0 < u) : H.error.value u ≤ 1 / 100 := (T.reg hu).err

/-- The good contour lies between `1/Λ` and `2/Λ`. -/
theorem good_bounds (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    1 / P.rate j u ≤ T.good σ j u ∧ T.good σ j u < 2 / P.rate j u := by
  obtain ⟨h0, h1, h2⟩ := T.lroot_spec σ j 0 hu
  refine ⟨?_, h1⟩
  have hb := (height_le_of_th H σ (le_refl j) (T.start_lt hu)
    (in_range (T.reg hu) T.hw (T.abs_lroot_le σ j 0 hu)) h0.le).2
  rw [h2] at hb
  have hl := (pi_div_two_sub_arccos (T.level_pos hu j 0).le (by linarith [T.level_le hu j 0])).2
  have hlev := T.level_le hu j 0
  have hpi : 3.14 < Real.pi := Real.pi_gt_d2
  have he := T.err_le hu
  have hΛ := (T.reg hu).rate_pos' j
  rw [div_le_iff₀ hΛ]
  have hpl : Real.pi / 2 * T.level j 0 u ≤ Real.pi / 2 * (1 / 100) :=
    mul_le_mul_of_nonneg_left hlev (by positivity)
  have : (3 / 2 : ℝ) ≤ Real.arccos (T.level j 0 u) := by linarith
  show 1 ≤ T.lroot σ j 0 u * P.rate j u
  have hgΛ : 0 ≤ T.lroot σ j 0 u * P.rate j u := by positivity
  have := mul_le_mul_of_nonneg_left (show 1 + H.error.value u ≤ 101 / 100 by linarith) hgΛ
  nlinarith

theorem cw_pos (j : Fin m) {u : ℝ} (hu : T.S0 < u) : 0 < T.cw j u := by
  have := T.ε_pos j; have := (T.reg hu).rate_pos' j; unfold cw; positivity

theorem cw_small (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.cw j u ≤ T.good σ j u / 100 := by
  have hg := (T.good_bounds σ j hu).1
  have hΛ := T.rate_ge_50 hu j
  have hε := T.join_le_rate hu j j
  have hε0 := T.ε_pos j
  unfold cw
  calc T.ε j / (4 * P.rate j u ^ 2) ≤ (1 / P.rate j u) / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
        nlinarith
    _ ≤ T.good σ j u / 100 := by linarith

theorem sw_pos (j : Fin m) {u : ℝ} (hu : T.S0 < u) : 0 < T.sw j u := by
  have := (T.reg hu).rate_pos' j; have := (T.reg hu).f_ge j; have := T.Cg_ge.1
  unfold sw; positivity

/-- Between the good contour and the level `ε/(2Λ)` there is room for collar and side
width. -/
theorem v1_sub_good (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.good σ j u + T.cw j u + T.sw j u < T.lroot σ j 1 u := by
  have hR := T.reg hu
  have hlt := T.lroot_lt σ j (show (0 : Fin 4) < 1 by decide) hu
  have hd := (th_diff_bounds hR T.hw σ (le_refl j) hlt.le (T.abs_lroot_le σ j 0 hu)
    (T.abs_lroot_le σ j 1 hu)).2
  rw [(T.lroot_spec σ j 1 hu).2.2, (T.lroot_spec σ j 0 hu).2.2] at hd
  have hac := arccos_sub_arccos (T.level_pos hu j 1).le (T.level_bounds hu j).2.2.2.1.le
    (by linarith [T.level_le hu j 0])
  have hΛ := T.rate_ge_50 hu j
  have hε0 := T.ε_pos j
  have he := T.err_le hu
  have hlev : T.level j 0 u - T.level j 1 u = T.ε j / (2 * P.rate j u) := by
    simp only [level]; field_simp; ring
  rw [hlev] at hac
  -- `v1 - good ≥ ε / (2.02 Λ²)`
  have hgap : T.ε j / (2 * P.rate j u) ≤ (101 / 100) * P.rate j u *
      (T.lroot σ j 1 u - T.lroot σ j 0 u) := by
    have := mul_le_mul_of_nonneg_right (show 1 + H.error.value u ≤ 101 / 100 by linarith)
      (mul_nonneg (by linarith : (0:ℝ) ≤ P.rate j u) (sub_nonneg.2 hlt.le))
    nlinarith
  -- side width is at most `ε / (5 Λ²)`
  have hsw : T.sw j u ≤ T.ε j / (5 * P.rate j u ^ 2) := by
    have hsq := T.rate_le_sq hu j
    have hf := hR.f_ge j
    have hCg := T.Cg_ge.1
    have hf8 : P.referenceLog j u ^ 2 ≤ (1 + P.referenceLog j u) ^ 8 := by
      calc P.referenceLog j u ^ 2 ≤ (1 + P.referenceLog j u) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
        _ ≤ (1 + P.referenceLog j u) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    unfold sw
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 5 * P.rate j u ^ 2 ≤ T.ε j * P.rate j u * (P.referenceLog j u ^ 2 / 400) := by
      have := mul_le_mul_of_nonneg_left hsq (show (0:ℝ) ≤ 5 * P.rate j u by linarith)
      nlinarith
    have h2 : T.ε j * P.rate j u * (P.referenceLog j u ^ 2 / 400) ≤
        T.ε j * (T.Cg * P.rate j u * (1 + P.referenceLog j u) ^ 8) := by
      have : P.referenceLog j u ^ 2 / 400 ≤ T.Cg * (1 + P.referenceLog j u) ^ 8 := by nlinarith
      have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ T.ε j * P.rate j u by positivity)
      nlinarith
    linarith
  have hcw : T.cw j u = T.ε j / (4 * P.rate j u ^ 2) := rfl
  have key : T.ε j / (4 * P.rate j u ^ 2) + T.ε j / (5 * P.rate j u ^ 2) <
      T.lroot σ j 1 u - T.lroot σ j 0 u := by
    have hΛ0 : 0 < P.rate j u := by linarith
    have : T.ε j / (2 * P.rate j u) / ((101 / 100) * P.rate j u) ≤
        T.lroot σ j 1 u - T.lroot σ j 0 u := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h2 : T.ε j / (4 * P.rate j u ^ 2) + T.ε j / (5 * P.rate j u ^ 2) <
        T.ε j / (2 * P.rate j u) / ((101 / 100) * P.rate j u) := by
      field_simp
      nlinarith
    linarith
  unfold good
  linarith


end Setup

end Hilbert16.PackageProofs.RetainedContours
