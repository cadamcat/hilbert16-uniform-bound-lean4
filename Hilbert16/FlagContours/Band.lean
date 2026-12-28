import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagContours.Pointwise
import Hilbert16.FlagContours.Regime
import Hilbert16.FlagContours.Slice
import Hilbert16.FlagContours.Trig
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
/-!
# Real parts of band scales at one point of a working room

At a point `atHeight σ u s` with `|s| ≤ 2/Λⱼ`, inside the regime, we compare
the real parts of the later scales with the own scale, bound the polynomial
margin, and prove positivity of the side barrier while the own cosine is at
least `ε/(2Λⱼ)`.
-/

noncomputable section

namespace Hilbert16.FlagContours

open Hilbert16.Blueprint
open Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

theorem in_range (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) {j : Fin m} {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u) : |s| < width / P.rate j u :=
  lt_of_le_of_lt hs (div_lt_div_of_pos_right (by linarith) (hR.rate_pos' j))

theorem scale_re_eq (L : BandDetermination P) (σ : Bool) (i : Fin m) (u s : ℝ) :
    (L.scale i (atHeight σ u s)).re = Real.exp (rl L σ i u s) * Real.cos (th L σ i u s) := by
  rw [BandDetermination.scale]; exact exp_lg_re L σ i u s

theorem rl_bounds (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) {j i : Fin m}
    (hji : j ≤ i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) :
    P.referenceLog i u - H.error.value u ≤ rl (D σ j) σ i u s ∧
      rl (D σ j) σ i u s ≤ P.referenceLog i u + H.error.value u := by
  have h := abs_le.1 (rl_close H σ hji hR.start_lt (in_range hR hw hs))
  constructor <;> linarith [h.1, h.2]

/-- Later real parts are controlled by the own cosine and the rate gap. -/
theorem later_re_upper (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j < i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u)
    (hcos : 0 ≤ Real.cos (th (D σ j) σ j u s)) :
    ((D σ j).scale i (atHeight σ u s)).re ≤
      Real.exp (P.referenceLog i u + H.error.value u) *
        (Real.cos (th (D σ j) σ j u s) + 4 * (P.rate j u - P.rate i u) / P.rate j u) := by
  have hr := in_range hR hw hs
  have hgap := th_gap_close H σ (le_refl j) hji hR.start_lt hr
  have hc := later_cos_upper (H.error.nonnegative u) (by linarith [hR.err]) (hR.rate_pos' j)
    (hR.rate_le hji.le) hs hgap
  rw [scale_re_eq]
  have hρ := (rl_bounds hR hw σ hji.le hs).2
  have hD : 0 ≤ 4 * (P.rate j u - P.rate i u) / P.rate j u := by
    have := hR.rate_le hji.le; have := hR.rate_pos' j
    apply div_nonneg _ this.le; linarith
  rcases le_or_gt 0 (Real.cos (th (D σ j) σ i u s)) with h0 | h0
  · calc Real.exp (rl (D σ j) σ i u s) * Real.cos (th (D σ j) σ i u s)
        ≤ Real.exp (P.referenceLog i u + H.error.value u) * Real.cos (th (D σ j) σ i u s) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hρ) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
  · have : Real.exp (rl (D σ j) σ i u s) * Real.cos (th (D σ j) σ i u s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le h0.le
    exact le_trans this (mul_nonneg (Real.exp_pos _).le (add_nonneg hcos hD))

/-- For nonnegative height the later phases lie between `0` and the own phase. -/
theorem later_phase (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j ≤ i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s) :
    0 ≤ th (D σ j) σ i u s ∧ th (D σ j) σ i u s ≤ th (D σ j) σ j u s := by
  have hr := in_range hR hw hs
  rcases hji.lt_or_eq with hji | hji
  · exact later_phase_between (by linarith [hR.err]) hs0 (hR.rate_pos' i).le
      (hR.rate_le hji.le) (th_close H σ hji.le hR.start_lt hr)
      (th_gap_close H σ (le_refl j) hji hR.start_lt hr)
  · subst hji
    have h := th_close H σ (le_refl j) hR.start_lt hr
    rw [abs_of_nonneg hs0] at h
    refine ⟨?_, le_rfl⟩
    have := hR.rate_pos' j
    have he := hR.err
    nlinarith [(abs_le.1 h).1, mul_nonneg hs0 this.le]

/-- Later real parts are nonnegative for nonnegative height below the vertical. -/
theorem later_re_nonneg (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool)
    {j i : Fin m} (hji : j ≤ i) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) (hs0 : 0 ≤ s)
    (hθ : th (D σ j) σ j u s ≤ Real.pi / 2) :
    0 ≤ ((D σ j).scale i (atHeight σ u s)).re := by
  obtain ⟨h0, h1⟩ := later_phase hR hw σ hji hs hs0
  rw [scale_re_eq]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith))

/-- One later term of the barrier is a small multiple of the own real part. -/
theorem later_term_small (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 0 ≤ w) {ε : ℝ} (hε : εmin ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hεm : 0 < εmin) (σ : Bool) {j i : Fin m} (hji : j < i) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u)
    (hcos : ε / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u s)) :
    w * ((D σ j).scale i (atHeight σ u s)).re ≤
      Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) / (50 * m) := by
  set c := Real.cos (th (D σ j) σ j u s) with hcdef
  have hΛj := hR.rate_pos' j
  have hε0 : 0 < ε := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (div_pos hε0 (by positivity)) hcos
  have hup := later_re_upper hR hw σ hji hs hc0.le
  set G := P.referenceLog j u - P.referenceLog i u with hG
  have hG10 := hR.gap_ge hji
  have hQ := (hR.gap j i hji).2
  rw [← hG] at hQ hG10
  have hgu := hR.gap_rate_upper hC hP hji
  rw [← hG] at hgu
  have hpl := plg_nonneg (Pw := Pw) (show (1 : ℝ) ≤ G by linarith)
  have hm : (1 : ℝ) ≤ m := by
    have : 0 < m := Fin.pos j
    exact_mod_cast this
  -- `1/Λ ≤ 2c/ε`
  have hinv : 1 / P.rate j u ≤ 2 * c / ε := by
    rw [div_le_div_iff₀ hΛj (by linarith)]
    rw [div_le_iff₀ (by positivity)] at hcos
    linarith
  have hD : 4 * (P.rate j u - P.rate i u) / P.rate j u ≤
      c * (8 * C * G * plg Pw G / ε) := by
    have h1 : 4 * (P.rate j u - P.rate i u) / P.rate j u ≤
        4 * (C * G * plg Pw G) * (1 / P.rate j u) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hCG : 0 ≤ C * G * plg Pw G := by
      have := (hR.gap_rate_lower hji); rw [← hG] at this
      nlinarith
    calc _ ≤ 4 * (C * G * plg Pw G) * (1 / P.rate j u) := h1
      _ ≤ 4 * (C * G * plg Pw G) * (2 * c / ε) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = c * (8 * C * G * plg Pw G / ε) := by ring
  have hsum : c + 4 * (P.rate j u - P.rate i u) / P.rate j u ≤
      c * (2 / ε) * (1 + 4 * C * G * plg Pw G) := by
    have h2 : 1 ≤ 2 / ε := by rw [le_div_iff₀ (by linarith)]; linarith
    have hCG : 0 ≤ C * G * plg Pw G := by
      have := (hR.gap_rate_lower hji); rw [← hG] at this
      have := hR.gap_rate_upper hC hP hji; rw [← hG] at this
      nlinarith
    have : c * (8 * C * G * plg Pw G / ε) = c * (2 / ε) * (4 * C * G * plg Pw G) := by ring
    nlinarith [mul_le_mul_of_nonneg_left h2 hc0.le]
  have hexp : Real.exp (P.referenceLog i u + H.error.value u) ≤
      Real.exp (P.referenceLog j u) * Real.exp (-G) * (51 / 50) := by
    rw [← Real.exp_add]
    have : P.referenceLog i u + H.error.value u = P.referenceLog j u + -G + H.error.value u := by
      rw [hG]; ring
    rw [this, Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have : Real.exp (H.error.value u) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 hR.err
    have h2 : Real.exp (1 / 100 : ℝ) ≤ 51 / 50 := by
      have := Real.exp_bound' (x := (1 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 2)
        (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    linarith
  have hgr : Real.exp (-G) * (1 + 4 * C * G * plg Pw G) = gapRatio C Pw G / 2 := by
    unfold gapRatio; ring
  have hQ' : w * gapRatio C Pw G ≤ εmin / (100 * m) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hfin : w * (Real.exp (P.referenceLog i u + H.error.value u) *
      (c + 4 * (P.rate j u - P.rate i u) / P.rate j u)) ≤
      Real.exp (P.referenceLog j u) * c / (50 * m) := by
    have hX := Real.exp_pos (P.referenceLog j u)
    have hgr0 : 0 ≤ gapRatio C Pw G := gapRatio_nonneg (by nlinarith [H.constant_positive])
      (by linarith)
    calc w * (Real.exp (P.referenceLog i u + H.error.value u) *
          (c + 4 * (P.rate j u - P.rate i u) / P.rate j u))
        ≤ w * (Real.exp (P.referenceLog j u) * Real.exp (-G) * (51 / 50) *
          (c * (2 / ε) * (1 + 4 * C * G * plg Pw G))) := by
          apply mul_le_mul_of_nonneg_left _ hwt
          have hD0 : 0 ≤ 4 * (P.rate j u - P.rate i u) / P.rate j u := by
            have := hR.rate_le hji.le
            apply div_nonneg _ hΛj.le; linarith
          apply mul_le_mul hexp hsum (by linarith) (by positivity)
      _ = Real.exp (P.referenceLog j u) * c * (51 / 50) * (1 / ε) *
          (w * gapRatio C Pw G) := by unfold gapRatio; field_simp
      _ ≤ Real.exp (P.referenceLog j u) * c * (51 / 50) * (1 / ε) * (εmin / (100 * m)) := by
          apply mul_le_mul_of_nonneg_left hQ'
          have : 0 < 1 / ε := by apply div_pos one_pos; linarith
          have := mul_pos (mul_pos hX hc0) (show (0:ℝ) < 51 / 50 by norm_num)
          positivity
      _ ≤ Real.exp (P.referenceLog j u) * c / (50 * m) := by
          have : (1 / ε) * εmin ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; exact hε
          rw [div_eq_mul_one_div (Real.exp (P.referenceLog j u) * c)]
          have hXc : 0 ≤ Real.exp (P.referenceLog j u) * c := by positivity
          calc Real.exp (P.referenceLog j u) * c * (51 / 50) * (1 / ε) * (εmin / (100 * m))
              = Real.exp (P.referenceLog j u) * c * ((51 / 50) / (100 * m)) * ((1 / ε) * εmin) := by
                ring
            _ ≤ Real.exp (P.referenceLog j u) * c * ((51 / 50) / (100 * m)) * 1 :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ ≤ Real.exp (P.referenceLog j u) * c * (1 / (50 * m)) := by
                rw [mul_one]
                apply mul_le_mul_of_nonneg_left _ hXc
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
  calc w * ((D σ j).scale i (atHeight σ u s)).re ≤
      w * (Real.exp (P.referenceLog i u + H.error.value u) *
        (c + 4 * (P.rate j u - P.rate i u) / P.rate j u)) := mul_le_mul_of_nonneg_left hup hwt
    _ ≤ _ := hfin

/-- The real part of the barrier, term by term. -/
theorem barrier_re (L : BandDetermination P) (j : Fin m) (A K : ℝ) (z : ℂ) :
    (L.barrier j A K z).re = (L.scale j z).re -
      A * ∑ i ∈ Finset.univ.filter (j < ·), (L.scale i z).re -
      (L.scale j z / Complex.exp ((K : ℂ) * Complex.log (L.logarithm j z))).re := by
  simp [BandDetermination.barrier, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum]

/-- The polynomial margin term in the barrier. -/
def margin (L : BandDetermination P) (j : Fin m) (K : ℝ) (z : ℂ) : ℂ :=
  L.scale j z / Complex.exp ((K : ℂ) * Complex.log (L.logarithm j z))

theorem rl_ge (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) (j : Fin m)
    {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) : 99 ≤ rl (D σ j) σ j u s := by
  have := (rl_bounds hR hw σ (le_refl j) hs).1
  have := hR.f_ge j; have := hR.err; linarith

theorem norm_margin (hR : Regime H C Pw w εmin u) (hw : 4 ≤ width) (σ : Bool) (j : Fin m)
    {K : ℝ} (hK2 : 2 ≤ K) {s : ℝ} (hs : |s| ≤ 2 / P.rate j u) :
    ‖margin (D σ j) j K (atHeight σ u s)‖ ≤
      Real.exp (rl (D σ j) σ j u s) / (rl (D σ j) σ j u s) ^ 2 := by
  have hρ := rl_ge hR hw σ j hs
  set L := (D σ j).logarithm j (atHeight σ u s) with hL
  have hLre : L.re = rl (D σ j) σ j u s := rfl
  have hL0 : L ≠ 0 := by intro h; rw [h] at hLre; simp at hLre; linarith
  rw [margin, BandDetermination.scale, ← hL, norm_exp_div_cpowK L K hL0, hLre]
  have hn : rl (D σ j) σ j u s ≤ ‖L‖ := by rw [← hLre]; exact Complex.re_le_norm L
  have h1 : ‖L‖ ^ (-K) ≤ (rl (D σ j) σ j u s) ^ (-K) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hn (by linarith)
  have h2 : (rl (D σ j) σ j u s) ^ (-K) ≤ (rl (D σ j) σ j u s) ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 : (rl (D σ j) σ j u s) ^ (-(2 : ℝ)) = 1 / (rl (D σ j) σ j u s) ^ 2 := by
    rw [Real.rpow_neg (by linarith), one_div]; norm_cast
  rw [div_eq_mul_one_div, ← h3]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le

theorem exp_err_le (hR : Regime H C Pw w εmin u) : Real.exp (H.error.value u) ≤ 51 / 50 := by
  have : Real.exp (H.error.value u) ≤ Real.exp (1 / 100) := Real.exp_le_exp.2 hR.err
  have h2 : Real.exp (1 / 100 : ℝ) ≤ 51 / 50 := by
    have := Real.exp_bound' (x := (1 / 100 : ℝ)) (by norm_num) (by norm_num) (n := 2)
      (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    linarith
  linarith

theorem exp_neg_err_ge (hR : Regime H C Pw w εmin u) :
    49 / 50 ≤ Real.exp (-H.error.value u) := by
  have h := Real.add_one_le_exp (-H.error.value u)
  have := hR.err; linarith

/-- The margin is small against the own real part above the level `ε/(2Λ)`. -/
theorem margin_re_small (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε : εmin ≤ ε)
    (hεm : 0 < εmin) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u)
    (hcos : ε / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u s)) :
    (margin (D σ j) j K (atHeight σ u s)).re ≤
      Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) / 50 := by
  have hn := norm_margin hR hw σ j hK2 hs
  have hre := Complex.re_le_norm (margin (D σ j) j K (atHeight σ u s))
  set ρ := rl (D σ j) σ j u s
  set f := P.referenceLog j u
  set c := Real.cos (th (D σ j) σ j u s)
  obtain ⟨hρ1, hρ2⟩ := rl_bounds hR hw σ (le_refl j) hs
  have hf := hR.f_ge j
  have he := hR.err
  have he0 := H.error.nonnegative u
  have hΛ := hR.rate_upper hC hP j
  have hΛ0 := hR.rate_pos' j
  have hQ := (hR.big j).2.1
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast Fin.pos j
  have hpl := one_le_plg (Pw := Pw) (show (1 : ℝ) ≤ f by linarith)
  -- `Λ ≤ ε f² / 2000`
  have hΛf : P.rate j u ≤ ε * f ^ 2 / 2000 := by
    have h1 : C * plg Pw f ≤ ε * f / 2000 := by
      have : 1000 * (m : ℝ) * w * (C * plg Pw f) ≤ εmin * f := by linarith
      have h2 : 2000 * (C * plg Pw f) ≤ 1000 * (m : ℝ) * w * (C * plg Pw f) := by
        have hCp : 0 ≤ C * plg Pw f := by nlinarith [H.constant_positive]
        have : (2000 : ℝ) ≤ 1000 * m * w := by nlinarith
        nlinarith
      nlinarith
    calc P.rate j u ≤ C * f * plg Pw f := hΛ
      _ = f * (C * plg Pw f) := by ring
      _ ≤ f * (ε * f / 2000) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = ε * f ^ 2 / 2000 := by ring
  have hε0 : 0 < ε := by linarith
  have hc : 1000 / f ^ 2 ≤ c := by
    calc 1000 / f ^ 2 = ε / (2 * (ε * f ^ 2 / 2000)) := by field_simp; ring
      _ ≤ ε / (2 * P.rate j u) := by
          apply div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
      _ ≤ c := hcos
  have hX : Real.exp ρ / ρ ^ 2 ≤ Real.exp f * (51 / 50) / (f * (49 / 50)) ^ 2 := by
    apply div_le_div₀ (by positivity)
    · rw [show f + H.error.value u = f + H.error.value u from rfl] at hρ2
      calc Real.exp ρ ≤ Real.exp (f + H.error.value u) := Real.exp_le_exp.2 hρ2
        _ = Real.exp f * Real.exp (H.error.value u) := Real.exp_add _ _
        _ ≤ Real.exp f * (51 / 50) := mul_le_mul_of_nonneg_left (exp_err_le hR) (Real.exp_pos _).le
    · positivity
    · have : f * (49 / 50) ≤ ρ := by linarith
      exact pow_le_pow_left₀ (by positivity) this 2
  have hY : Real.exp f * (51 / 50) / (f * (49 / 50)) ^ 2 ≤ Real.exp f * c / 50 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hEf := Real.exp_pos f
    have : 1000 ≤ c * f ^ 2 := by rwa [div_le_iff₀ (by positivity)] at hc
    nlinarith
  linarith

/-- Positivity of the barrier while the own cosine is at least `ε/(2Λ)`. -/
theorem barrier_re_pos (hR : Regime H C Pw w εmin u) (hC : H.constant ≤ C)
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε : εmin ≤ ε)
    (hε2 : ε ≤ 1 / 2) (hεm : 0 < εmin) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) {s : ℝ}
    (hs : |s| ≤ 2 / P.rate j u)
    (hcos : ε / (2 * P.rate j u) ≤ Real.cos (th (D σ j) σ j u s)) :
    0 < ((D σ j).barrier j w K (atHeight σ u s)).re := by
  rw [barrier_re]
  have hΛ0 := hR.rate_pos' j
  have hε0 : 0 < ε := by linarith
  have hc0 : 0 < Real.cos (th (D σ j) σ j u s) := lt_of_lt_of_le (by positivity) hcos
  set X := Real.exp (P.referenceLog j u) * Real.cos (th (D σ j) σ j u s) with hX
  have hX0 : 0 < X := by positivity
  have hm : (0 : ℝ) < m := by exact_mod_cast Fin.pos j
  -- the own term
  have hown : X * (49 / 50) ≤ ((D σ j).scale j (atHeight σ u s)).re := by
    rw [scale_re_eq]
    have hρ := (rl_bounds hR hw σ (le_refl j) hs).1
    have : Real.exp (P.referenceLog j u) * (49 / 50) ≤ Real.exp (rl (D σ j) σ j u s) := by
      calc Real.exp (P.referenceLog j u) * (49 / 50)
          ≤ Real.exp (P.referenceLog j u) * Real.exp (-H.error.value u) :=
            mul_le_mul_of_nonneg_left (exp_neg_err_ge hR) (Real.exp_pos _).le
        _ = Real.exp (P.referenceLog j u - H.error.value u) := by
            rw [← Real.exp_add]; ring_nf
        _ ≤ _ := Real.exp_le_exp.2 hρ
    rw [hX]; nlinarith
  -- the later terms
  have hlater : w * ∑ i ∈ Finset.univ.filter (j < ·), ((D σ j).scale i (atHeight σ u s)).re ≤
      X / 50 := by
    rw [Finset.mul_sum]
    calc ∑ i ∈ Finset.univ.filter (j < ·), w * ((D σ j).scale i (atHeight σ u s)).re
        ≤ ∑ _i ∈ Finset.univ.filter (j < ·), X / (50 * m) := by
          apply Finset.sum_le_sum
          intro i hi
          exact later_term_small hR hC hP hw (by linarith) hε hε2 hεm σ
            (Finset.mem_filter.1 hi).2 hs hcos
      _ = ((Finset.univ.filter (j < ·)).card : ℝ) * (X / (50 * m)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (X / (50 * m)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have := Finset.card_filter_le (Finset.univ : Finset (Fin m)) (j < ·)
          rw [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
      _ = X / 50 := by field_simp
  have hmar := margin_re_small hR hC hP hw hwt hε hεm σ j hK2 hs hcos
  rw [margin] at hmar
  linarith

end Hilbert16.FlagContours
