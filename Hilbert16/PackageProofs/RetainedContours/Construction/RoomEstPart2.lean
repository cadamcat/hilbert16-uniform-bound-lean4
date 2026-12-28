import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Band
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.RoomEstPart1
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


end Setup

end Hilbert16.PackageProofs.RetainedContours
