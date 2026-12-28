import Hilbert16.Blueprint.FlagCalculus.PathsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.RetainedContours.Construction.BandPart1
import Hilbert16.PackageProofs.RetainedContours.Construction.Regime
import Hilbert16.PackageProofs.RetainedContours.Construction.Slice
import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}
  {D : Bool → Fin m → BandDetermination P} {N : ℕ} {width start : ℝ}
  {H : PathEstimates P D N width start} {C : ℝ} {Pw : ℕ} {w εmin u : ℝ}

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
    (hε2 : 4 * ε * εmin ≤ 1) (hεm : 0 < εmin) (σ : Bool) (j : Fin m) {K : ℝ} (hK2 : 2 ≤ K) {s : ℝ}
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
          exact later_term_small hR hC hP hw hwt hε hε2 hεm σ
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

end Hilbert16.PackageProofs.RetainedContours
