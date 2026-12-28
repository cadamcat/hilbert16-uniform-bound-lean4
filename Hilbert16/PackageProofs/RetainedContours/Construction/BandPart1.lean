import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.Pointwise
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
/-!
# Real parts of band scales at one point of a working room

At a point `atHeight σ u s` with `|s| ≤ 2/Λⱼ`, inside the regime, we compare
the real parts of the later scales with the own scale, bound the polynomial
margin, and prove positivity of the side barrier while the own cosine is at
least `ε/(2Λⱼ)`.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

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
    (hP : H.polylogPower ≤ Pw) (hw : 4 ≤ width) (hwt : 2 ≤ w) {ε : ℝ} (hε : εmin ≤ ε)
    (hε2 : 4 * ε * εmin ≤ 1) (hεm : 0 < εmin) (σ : Bool) {j i : Fin m} (hji : j < i) {s : ℝ}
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
      c * (2 / ε) * (1 + 4 * C * G * plg Pw G) * (33 / 32) := by
    have join := hR.join_le_gap_rate hC hP hwt hε2 hji
    rw [← hG] at join
    have h2 : 1 ≤ 2 / ε * (C * G * plg Pw G / 8) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε0]; linarith
    have hCG : 0 ≤ C * G * plg Pw G := by
      have := (hR.gap_rate_lower hji); rw [← hG] at this
      have := hR.gap_rate_upper hC hP hji; rw [← hG] at this
      nlinarith
    have same : c * (8 * C * G * plg Pw G / ε) = c * (2 / ε) * (4 * C * G * plg Pw G) := by ring
    have own := mul_le_mul_of_nonneg_left h2 hc0.le
    have scale0 : 0 ≤ c * (2 / ε) := by positivity
    calc c + 4 * (P.rate j u - P.rate i u) / P.rate j u
        ≤ c * (2 / ε * (C * G * plg Pw G / 8)) + c * (2 / ε) * (4 * C * G * plg Pw G) := by linarith
      _ = c * (2 / ε) * (4 * C * G * plg Pw G * (33 / 32)) := by ring
      _ ≤ c * (2 / ε) * ((1 + 4 * C * G * plg Pw G) * (33 / 32)) :=
          mul_le_mul_of_nonneg_left (by linarith) scale0
      _ = _ := by ring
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
          (c * (2 / ε) * (1 + 4 * C * G * plg Pw G) * (33 / 32))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          have hD0 : 0 ≤ 4 * (P.rate j u - P.rate i u) / P.rate j u := by
            have := hR.rate_le hji.le
            apply div_nonneg _ hΛj.le; linarith
          apply mul_le_mul hexp hsum (by linarith) (by positivity)
      _ = Real.exp (P.referenceLog j u) * c * (1683 / 1600) * (1 / ε) *
          (w * gapRatio C Pw G) := by unfold gapRatio; field_simp; ring
      _ ≤ Real.exp (P.referenceLog j u) * c * (1683 / 1600) * (1 / ε) * (εmin / (100 * m)) := by
          apply mul_le_mul_of_nonneg_left hQ'
          have : 0 < 1 / ε := by apply div_pos one_pos; linarith
          have := mul_pos (mul_pos hX hc0) (show (0:ℝ) < 1683 / 1600 by norm_num)
          positivity
      _ ≤ Real.exp (P.referenceLog j u) * c / (50 * m) := by
          have : (1 / ε) * εmin ≤ 1 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)]; exact hε
          rw [div_eq_mul_one_div (Real.exp (P.referenceLog j u) * c)]
          have hXc : 0 ≤ Real.exp (P.referenceLog j u) * c := by positivity
          calc Real.exp (P.referenceLog j u) * c * (1683 / 1600) * (1 / ε) * (εmin / (100 * m))
              = Real.exp (P.referenceLog j u) * c * ((1683 / 1600) / (100 * m)) * ((1 / ε) * εmin) := by
                ring
            _ ≤ Real.exp (P.referenceLog j u) * c * ((1683 / 1600) / (100 * m)) * 1 :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ ≤ Real.exp (P.referenceLog j u) * c * (1 / (50 * m)) := by
                rw [mul_one]
                apply mul_le_mul_of_nonneg_left _ hXc
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
  calc w * ((D σ j).scale i (atHeight σ u s)).re ≤
      w * (Real.exp (P.referenceLog i u + H.error.value u) *
        (c + 4 * (P.rate j u - P.rate i u) / P.rate j u)) := mul_le_mul_of_nonneg_left hup (by linarith)
    _ ≤ _ := hfin


end Hilbert16.PackageProofs.RetainedContours
