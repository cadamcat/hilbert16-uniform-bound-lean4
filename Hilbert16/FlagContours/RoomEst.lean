import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.FlagContours.Band
import Hilbert16.FlagContours.PhaseRoot
import Hilbert16.FlagContours.Pointwise
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Room
import Hilbert16.FlagContours.Side
import Hilbert16.FlagContours.SideDeriv
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart4
/-!
# Estimates in one working room

Positions of the collar, the side and the upper boundary relative to the
good contour, and the real-part estimates on the collar, the owning fringe and
the whole room.
-/

noncomputable section

namespace Hilbert16.FlagContours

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
    (hε : ε ≤ 1 / 2) (hcj : cj ≤ (126 / 100) * ε / Λj) (hΛ : Λj - Λi ≤ Cc) (hΛ0 : 0 ≤ Λj - Λi)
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
  have hε := (T.hε j).2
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

/-- Beyond the vertical window there is room for the side width. -/
theorem v2_add_sw (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.lroot σ j 2 u + T.sw j u < T.upr σ j u := by
  have hR := T.reg hu
  have hlt := T.lroot_lt σ j (show (2 : Fin 4) < 3 by decide) hu
  have hd := (th_diff_bounds hR T.hw σ (le_refl j) hlt.le (T.abs_lroot_le σ j 2 hu)
    (T.abs_lroot_le σ j 3 hu)).2
  rw [(T.lroot_spec σ j 3 hu).2.2, (T.lroot_spec σ j 2 hu).2.2] at hd
  have hac := arccos_sub_arccos (T.level_pos hu j 3).le (T.level_bounds hu j).2.1.le
    (by linarith [T.level_le hu j 2])
  have hΛ := T.rate_ge_50 hu j
  have he := T.err_le hu
  have hf := hR.f_ge j
  have hp := T.fpow_pos hu j
  set Fk := P.referenceLog j u ^ (T.K + 1) with hFk
  have hlev : T.level j 2 u - T.level j 3 u = 1 / (64 * Fk) := by
    simp only [level]; rw [← hFk]; field_simp; ring
  rw [hlev] at hac
  have hgap : 1 / (64 * Fk) ≤ (101 / 100) * P.rate j u * (T.lroot σ j 3 u - T.lroot σ j 2 u) := by
    have := mul_le_mul_of_nonneg_right (show 1 + H.error.value u ≤ 101 / 100 by linarith)
      (mul_nonneg (by linarith : (0:ℝ) ≤ P.rate j u) (sub_nonneg.2 hlt.le))
    nlinarith
  -- `f^(K+1) ≤ (1+f)^5`
  have hF5 : Fk ≤ (1 + P.referenceLog j u) ^ 5 := by
    have h1 : Fk ≤ P.referenceLog j u ^ (5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [T.hK4])
    have h2 : P.referenceLog j u ^ (5 : ℝ) = P.referenceLog j u ^ 5 := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h2] at h1
    exact h1.trans (pow_le_pow_left₀ (by linarith) (by linarith) 5)
  have hCg := T.Cg_ge.1
  have hsw : T.sw j u ≤ 1 / (100 * P.rate j u * (1 + P.referenceLog j u) ^ 8) := by
    unfold sw
    apply one_div_le_one_div_of_le (by positivity)
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCg (by linarith)) (by positivity)
  have h58 : (1 + P.referenceLog j u) ^ 5 * 2 ≤ (1 + P.referenceLog j u) ^ 8 := by
    have h1 : (2 : ℝ) ≤ (1 + P.referenceLog j u) ^ 3 := by
      have : (1 : ℝ) ≤ 1 + P.referenceLog j u := by linarith
      have := le_self_pow₀ this (show (3 : ℕ) ≠ 0 by norm_num)
      linarith
    calc (1 + P.referenceLog j u) ^ 5 * 2 ≤ (1 + P.referenceLog j u) ^ 5 *
          (1 + P.referenceLog j u) ^ 3 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 + P.referenceLog j u) ^ 8 := by ring
  have hΛ0 : 0 < P.rate j u := by linarith
  have : T.lroot σ j 3 u - T.lroot σ j 2 u ≥ 1 / (64 * Fk) / ((101 / 100) * P.rate j u) := by
    rw [ge_iff_le, div_le_iff₀ (by positivity)]; linarith
  have h2 : 1 / (100 * P.rate j u * (1 + P.referenceLog j u) ^ 8) <
      1 / (64 * Fk) / ((101 / 100) * P.rate j u) := by
    rw [div_div, one_div_lt_one_div (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hF5 (show (0:ℝ) ≤ 64 * (101/100) * P.rate j u by positivity),
      mul_le_mul_of_nonneg_left h58 (show (0:ℝ) ≤ 50 * P.rate j u by positivity)]
  unfold upr
  linarith

/-- Points of a room: from `-good/4` up to the upper boundary. -/
def InRoom (σ : Bool) (j : Fin m) (u t : ℝ) : Prop :=
  -(T.good σ j u / 4) ≤ t ∧ t < T.upr σ j u

theorem InRoom.habs {σ : Bool} {j : Fin m} {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) : |t| ≤ 2 / P.rate j u := by
  have hg := T.good_bounds σ j hu
  have hup := T.lroot_spec σ j 3 hu
  have hg0 : 0 < T.good σ j u := lt_of_lt_of_le (by have := (T.reg hu).rate_pos' j; positivity)
    hg.1
  rw [abs_le]; constructor
  · linarith [ht.1]
  · have : T.upr σ j u < 2 / P.rate j u := hup.2.1
    linarith [ht.2]

/-- Below the upper boundary the own phase is below `arccos (1/(64 f^(K+1)))`. -/
theorem InRoom.th_lt {σ : Bool} {j : Fin m} {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) : th (D σ j) σ j u t < Real.arccos (T.level j 3 u) := by
  rw [← (T.lroot_spec σ j 3 hu).2.2]
  exact (T.th_lt_iff hu σ (le_refl j) (ht.habs T hu) (T.abs_lroot_le σ j 3 hu)).2 ht.2

/-- For negative heights in a room all phases are small. -/
theorem InRoom.abs_th_of_neg {σ : Bool} {j i : Fin m} (hji : j ≤ i) {u t : ℝ}
    (hu : T.S0 < u) (ht : T.InRoom σ j u t) (ht0 : t < 0) :
    |th (D σ j) σ i u t| ≤ 51 / 100 := by
  have hR := T.reg hu
  have hg := (T.good_bounds σ j hu).2
  have hc := abs_le.1 (th_close H σ hji (T.start_lt hu) (in_range hR T.hw (ht.habs T hu)))
  rw [abs_of_neg ht0] at hc
  have hΛi := hR.rate_le hji
  have hΛ0 := hR.rate_pos' i
  have hΛj := hR.rate_pos' j
  have he := T.err_le hu
  have he0 := H.error.nonnegative u
  -- `-t ≤ 1/(2Λj)`
  have ht1 : -t * P.rate j u ≤ 1 / 2 := by
    have : -t ≤ T.good σ j u / 4 := by linarith [ht.1]
    have h2 : T.good σ j u / 4 * P.rate j u < 1 / 2 := by
      have := mul_lt_mul_of_pos_right hg hΛj
      rw [div_mul_cancel₀ _ hΛj.ne'] at this; linarith
    nlinarith
  have ht2 : -t * P.rate i u ≤ 1 / 2 := by nlinarith
  rw [abs_le]; constructor <;> nlinarith

theorem cos_ge_of_abs_le {x c : ℝ} (hx : |x| ≤ c) (hc : c ≤ 2) : 1 - c ^ 2 / 2 ≤ Real.cos x := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  have : x ^ 2 ≤ c ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  linarith

/-- The pure arithmetic of the retained buffer in the case of comparable rates. -/
theorem retained_arith {f Y A : ℝ} (hf : 100 ≤ f) (hY : Y = A * f) (hY1 : 1 ≤ Y)
    (hA : 66 * A ^ 5 ≤ f ^ 3) :
    66 * Y ^ 5 ≤ (1 + f) ^ 8 := by
  have hA0 : 0 ≤ A := by
    by_contra h; push Not at h
    have : A * f < 0 := mul_neg_of_neg_of_pos h (by linarith)
    linarith
  rw [hY, mul_pow]
  have h1 : 66 * A ^ 5 * f ^ 5 ≤ f ^ 3 * f ^ 5 := mul_le_mul_of_nonneg_right hA (by positivity)
  have h2 : f ^ 3 * f ^ 5 = f ^ 8 := by ring
  have h3 : f ^ 8 ≤ (1 + f) ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
  calc 66 * (A ^ 5 * f ^ 5) = 66 * A ^ 5 * f ^ 5 := by ring
    _ ≤ (1 + f) ^ 8 := by linarith

/-- Every retained node has a polynomial buffer throughout the room. -/
theorem retained (σ : Bool) {j i : Fin m} (hji : j ≤ i) {u t : ℝ} (hu : T.S0 < u)
    (ht : T.InRoom σ j u t) :
    Real.exp (P.referenceLog i u) / (1 + P.referenceLog i u) ^ 8 ≤
      ((D σ j).scale i (atHeight σ u t)).re := by
  have hR := T.reg hu
  have hta := ht.habs T hu
  have he := T.err_le hu
  have he0 := H.error.nonnegative u
  have hfi := hR.f_ge i
  -- it suffices to bound the cosine
  suffices hc : 1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49) ≤ Real.cos (th (D σ j) σ i u t) by
    rw [scale_re_eq]
    have hρ := (rl_bounds hR T.hw σ hji hta).1
    have hexp : Real.exp (P.referenceLog i u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ i u t) := by
      calc Real.exp (P.referenceLog i u) * (49 / 50)
          ≤ Real.exp (P.referenceLog i u) * Real.exp (-H.error.value u) :=
            mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
        _ = Real.exp (P.referenceLog i u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 hρ
    have hc0 : 0 ≤ 1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49) := by positivity
    calc Real.exp (P.referenceLog i u) / (1 + P.referenceLog i u) ^ 8
        = Real.exp (P.referenceLog i u) * (49 / 50) *
          (1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49)) := by field_simp
      _ ≤ Real.exp (rl (D σ j) σ i u t) * Real.cos (th (D σ j) σ i u t) :=
          mul_le_mul hexp hc (by positivity) (Real.exp_pos _).le
  have hsmall : 1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49) ≤ 1 / 100 := by
    have : (2 : ℝ) ^ 8 ≤ (1 + P.referenceLog i u) ^ 8 :=
      pow_le_pow_left₀ (by norm_num) (by linarith) 8
    rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rcases lt_or_ge t 0 with ht0 | ht0
  · have := cos_ge_of_abs_le (ht.abs_th_of_neg T hji hu ht0) (by norm_num)
    linarith
  · obtain ⟨hθ0, hθ1⟩ := later_phase hR T.hw σ hji hta ht0
    have hθj := ht.th_lt T hu
    have hpi := T.arccos_level_le_pi_div_two hu j 3
    by_cases hΛ : P.rate i u ≤ P.rate j u / 2
    · -- the later phase is at most `1.01`
      have hc := abs_le.1 (th_close H σ hji (T.start_lt hu) (in_range hR T.hw hta))
      rw [abs_of_nonneg ht0] at hc
      have hΛj := hR.rate_pos' j
      have ht2 : t * P.rate j u ≤ 2 := by
        rw [abs_of_nonneg ht0] at hta
        rwa [le_div_iff₀ hΛj] at hta
      have hθ : |th (D σ j) σ i u t| ≤ 101 / 100 := by
        rw [abs_of_nonneg hθ0]
        have h1 : t * P.rate i u ≤ t * (P.rate j u / 2) := mul_le_mul_of_nonneg_left hΛ ht0
        have h2 : H.error.value u * t * P.rate i u ≤ (1 / 100) * (t * P.rate i u) := by
          have := mul_le_mul_of_nonneg_right he (mul_nonneg ht0 (hR.rate_pos' i).le)
          linarith
        have h3 : 0 ≤ t * P.rate i u := mul_nonneg ht0 (hR.rate_pos' i).le
        linarith [hc.2]
      have := cos_ge_of_abs_le hθ (by norm_num)
      linarith
    · push Not at hΛ
      have hcj : T.level j 3 u ≤ Real.cos (th (D σ j) σ i u t) := by
        have h1 : Real.cos (th (D σ j) σ j u t) ≤ Real.cos (th (D σ j) σ i u t) :=
          Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ1
        have h2 : Real.cos (Real.arccos (T.level j 3 u)) ≤ Real.cos (th (D σ j) σ j u t) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) hθj.le
        rw [Real.cos_arccos (by linarith [T.level_pos hu j 3]) (by linarith [T.level_le hu j 3])]
          at h2
        linarith
      -- `f_j ≤ Y := 4 C f_i polylog f_i`
      set Y := 4 * T.C * P.referenceLog i u * plg T.Pw (P.referenceLog i u) with hYdef
      have hfj : P.referenceLog j u ≤ Y := by
        have h1 := hR.rate_lower j
        have h2 := hR.rate_upper T.hC T.hP i
        rw [hYdef]; linarith
      have hfj100 := hR.f_ge j
      have hpowY : P.referenceLog j u ^ (T.K + 1) ≤ Y ^ 5 := by
        have h1 : P.referenceLog j u ^ (T.K + 1) ≤ Y ^ (T.K + 1) :=
          Real.rpow_le_rpow (by linarith) hfj (by linarith [T.hK2])
        have h2 : Y ^ (T.K + 1) ≤ Y ^ (5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [T.hK4])
        have h3 : Y ^ (5 : ℝ) = Y ^ 5 := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [h3] at h2
        linarith
      have hQ := (hR.big i).2.2
      have hYeq : Y = 4 * T.C * plg T.Pw (P.referenceLog i u) * P.referenceLog i u := by
        rw [hYdef]; ring
      have hY8 := retained_arith (Y := Y) (A := 4 * T.C * plg T.Pw (P.referenceLog i u)) hfi
        hYeq (by linarith) hQ
      have hlev : 1 / (1 + P.referenceLog i u) ^ 8 * (50 / 49) ≤ T.level j 3 u := by
        simp only [level]
        have hp := T.fpow_pos hu j
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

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
  have := join_arith (Real.exp_pos _) (Real.exp_pos _).le hΛ (T.hε j).2 hcos hΛu hΛ0 hnn hZ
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

/-- The own real part on the good contour. -/
theorem good_lower (σ : Bool) (j : Fin m) {u : ℝ} (hu : T.S0 < u) :
    T.ε j * P.joinCost j u / T.Cg ≤
      ((D σ j).scale j (atHeight σ u (T.good σ j u))).re := by
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  have hta := T.abs_lroot_le σ j 0 hu
  rw [scale_re_eq]
  have hc : Real.cos (th (D σ j) σ j u (T.good σ j u)) = T.ε j / P.rate j u := by
    have := (T.lroot_spec σ j 0 hu).2.2
    unfold good; rw [this, Real.cos_arccos (by linarith [T.level_pos hu j 0])
      (by linarith [T.level_le hu j 0])]; rfl
  rw [hc, FreePath.joinCost, FreePath.scale]
  have hρ := (rl_bounds hR T.hw σ (le_refl j) hta).1
  have hexp : Real.exp (P.referenceLog j u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ j u (T.good σ j u)) := by
    calc Real.exp (P.referenceLog j u) * (49 / 50)
        ≤ Real.exp (P.referenceLog j u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
      _ = Real.exp (P.referenceLog j u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ
  have hCg := T.Cg_ge.1
  have hε := T.ε_pos j
  calc T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u) / T.Cg
      ≤ Real.exp (P.referenceLog j u) * (49 / 50) * (T.ε j / P.rate j u) := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ Real.exp (P.referenceLog j u) * (T.ε j / P.rate j u) := by positivity
        calc T.ε j * (Real.exp (P.referenceLog j u) / P.rate j u)
            = Real.exp (P.referenceLog j u) * (T.ε j / P.rate j u) * 1 := by ring
          _ ≤ Real.exp (P.referenceLog j u) * (T.ε j / P.rate j u) * ((49 / 50) * T.Cg) :=
              mul_le_mul_of_nonneg_left (by nlinarith) this
          _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (by positivity)

/-- The later real parts on the good contour. -/
theorem good_later (σ : Bool) {j i : Fin m} (hji : j < i) {u : ℝ} (hu : T.S0 < u) :
    let comparison := P.scale i u * (T.ε j + P.rate j u - P.rate i u) / P.rate j u
    comparison / T.Cg ≤ ((D σ j).scale i (atHeight σ u (T.good σ j u))).re ∧
      ((D σ j).scale i (atHeight σ u (T.good σ j u))).re ≤ T.Cg * comparison := by
  intro comparison
  have hR := T.reg hu
  have hΛ := hR.rate_pos' j
  have hta := T.abs_lroot_le σ j 0 hu
  have hr := in_range hR T.hw hta
  have hg0 := (T.lroot_spec σ j 0 hu).1
  have hgl := good_later_cos (T.err_le hu) (T.level_pos hu j 0).le
    (by linarith [T.level_le hu j 0]) (T.lroot_spec σ j 0 hu).2.2 hg0.le
    (T.lroot_spec σ j 0 hu).2.1.le hΛ (hR.rate_pos' i).le (hR.rate_le hji.le)
    (th_close H σ (le_refl j) hR.start_lt hr) (th_close H σ hji.le hR.start_lt hr)
    (th_gap_close H σ (le_refl j) hji hR.start_lt hr)
  have hlev : T.level j 0 u + (P.rate j u - P.rate i u) / P.rate j u =
      (T.ε j + P.rate j u - P.rate i u) / P.rate j u := by
    simp only [level]; field_simp; ring
  rw [hlev] at hgl
  set a := (T.ε j + P.rate j u - P.rate i u) / P.rate j u with ha
  have ha0 : 0 ≤ a := by
    rw [ha]; apply div_nonneg _ hΛ.le; have := T.ε_pos j; have := hR.rate_le hji.le; linarith
  have hcomp : comparison = Real.exp (P.referenceLog i u) * a := by
    simp only [comparison, FreePath.scale, ha]; ring
  rw [hcomp, scale_re_eq]
  obtain ⟨hρ1, hρ2⟩ := rl_bounds hR T.hw σ hji.le hta
  have hE := Real.exp_pos (P.referenceLog i u)
  have hlo : Real.exp (P.referenceLog i u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ i u (T.good σ j u)) := by
    calc Real.exp (P.referenceLog i u) * (49 / 50)
        ≤ Real.exp (P.referenceLog i u) * Real.exp (-H.error.value u) :=
          mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) hE.le
      _ = Real.exp (P.referenceLog i u - H.error.value u) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := Real.exp_le_exp.2 hρ1
  have hhi : Real.exp (rl (D σ j) σ i u (T.good σ j u)) ≤ Real.exp (P.referenceLog i u) * (51 / 50) := by
    calc Real.exp (rl (D σ j) σ i u (T.good σ j u)) ≤ Real.exp (P.referenceLog i u + H.error.value u) :=
          Real.exp_le_exp.2 hρ2
      _ = Real.exp (P.referenceLog i u) * Real.exp (H.error.value u) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_err_le hR) hE.le
  have hCg := T.Cg_ge.1
  have hc1 := hgl.1
  have hc2 := hgl.2
  have hcos0 : 0 ≤ Real.cos (th (D σ j) σ i u (T.good σ j u)) := le_trans (by positivity) hc1
  constructor
  · calc Real.exp (P.referenceLog i u) * a / T.Cg ≤
          Real.exp (P.referenceLog i u) * (49 / 50) * (1 / 2 * a) := by
          rw [div_le_iff₀ (by linarith)]
          have : 0 ≤ Real.exp (P.referenceLog i u) * a := by positivity
          nlinarith
      _ ≤ _ := mul_le_mul hlo hc1 (by positivity) (Real.exp_pos _).le
  · calc Real.exp (rl (D σ j) σ i u (T.good σ j u)) * Real.cos (th (D σ j) σ i u (T.good σ j u))
        ≤ Real.exp (P.referenceLog i u) * (51 / 50) * (4 * a) :=
          mul_le_mul hhi hc2 hcos0 (by positivity)
      _ ≤ T.Cg * (Real.exp (P.referenceLog i u) * a) := by
          have : 0 ≤ Real.exp (P.referenceLog i u) * a := by positivity
          nlinarith

end Setup

end Hilbert16.FlagContours
