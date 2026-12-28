import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.ContactBins
import Hilbert16.ScalarSubdivision.ContactCharts
import Hilbert16.ScalarSubdivision.DefinableOperations
import Hilbert16.ScalarSubdivision.DefinableTuples
import Hilbert16.ScalarSubdivision.ScalarRestrictions
/-! # Clock bands for a later profile tolerance

A positive pure-time power that stays below `ε` on `0 < τ < g` is bounded
by `ε` at the ceiling. A negative power that stays below `ε` on `τ > f`
is bounded by `ε` at the floor. In each case the nonsmall ratio lies in a
compact interval. Bands and contact baselines are constant multiples of
that bound, so the coefficient itself is not a cut.
Source: 09-subdivision.tex:113–146.
-/

noncomputable section

namespace Hilbert16.TerminalModels

open Set Hilbert16.ScalarSubdivision Hilbert16.Blueprint
open Hilbert16.Preparation (GloballySubanalytic GloballySubanalyticOn)

theorem smallness_ratio_pos {η ε r : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    0 < (η / ε) ^ r⁻¹ :=
  Real.rpow_pos_of_pos (div_pos hη hε) _

theorem smallness_ratio_le_one {η ε r : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hle : η ≤ ε) (hr : 0 < r) : (η / ε) ^ r⁻¹ ≤ 1 :=
  Real.rpow_le_one (div_nonneg (le_of_lt hη) (le_of_lt hε))
    ((div_le_one hε).mpr hle) (inv_nonneg.mpr (le_of_lt hr))

/-- Smallness on the whole open interval passes to the ceiling. -/
theorem monomial_endpoint_le {b g r ε : ℝ} (hr : 0 < r) (hg : 0 < g)
    (hsmall : ∀ τ, 0 < τ → τ < g → |b| * τ ^ r < ε) :
    |b| * g ^ r ≤ ε := by
  have hhalf : 0 < g / 2 := by linarith
  have hhalfg : g / 2 < g := by linarith
  have hε : 0 < ε :=
    lt_of_le_of_lt (mul_nonneg (abs_nonneg b) (Real.rpow_nonneg (le_of_lt hhalf) r))
      (hsmall _ hhalf hhalfg)
  by_contra hgt
  have hgt : ε < |b| * g ^ r := (not_le.mp hgt)
  have hgr : 0 < g ^ r := Real.rpow_pos_of_pos hg r
  have hb : 0 < |b| := (mul_pos_iff_of_pos_right hgr).mp (lt_trans hε hgt)
  have hden : 0 < |b| * g ^ r := mul_pos hb hgr
  set ρ : ℝ := ε / (|b| * g ^ r)
  have hρ1 : ρ < 1 := (div_lt_one hden).mpr hgt
  have hρ0 : 0 < ρ := div_pos hε hden
  set t : ℝ := (ρ + 1) / 2
  have htwo : (0 : ℝ) < 2 := by norm_num
  have ht0 : 0 < t := by
    dsimp [t]
    exact div_pos (add_pos hρ0 zero_lt_one) htwo
  have ht1 : t < 1 := by
    dsimp [t]
    exact (div_lt_one htwo).mpr (by linarith)
  have htρ : ρ < t := by
    dsimp [t]
    have : ρ * 2 < ρ + 1 := by linarith
    exact (lt_div_iff₀ htwo).mpr this
  have hroot0 : 0 < t ^ r⁻¹ := Real.rpow_pos_of_pos ht0 _
  have hroot1 : t ^ r⁻¹ < 1 := Real.rpow_lt_one (le_of_lt ht0) ht1 (inv_pos.mpr hr)
  set τ : ℝ := g * t ^ r⁻¹ with hτeq
  have hτ0 : 0 < τ := mul_pos hg hroot0
  have hτg : τ < g := by
    calc
      τ = t ^ r⁻¹ * g := by rw [hτeq, mul_comm]
      _ < 1 * g := mul_lt_mul_of_pos_right hroot1 hg
      _ = g := one_mul g
  have hερ : |b| * g ^ r * ρ = ε := by simpa [ρ] using mul_div_cancel₀ ε hden.ne'
  have hpow : τ ^ r = g ^ r * t := by
    calc
      τ ^ r = (g * t ^ r⁻¹) ^ r := by rw [hτeq]
      _ = g ^ r * (t ^ r⁻¹) ^ r :=
        Real.mul_rpow (le_of_lt hg) (le_of_lt hroot0)
      _ = g ^ r * t ^ (r⁻¹ * r) := by rw [← Real.rpow_mul (le_of_lt ht0)]
      _ = g ^ r * t ^ (1 : ℝ) := by rw [inv_mul_cancel₀ hr.ne']
      _ = g ^ r * t := by rw [Real.rpow_one]
  have hbig : ε < |b| * τ ^ r := by
    rw [hpow, ← mul_assoc]
    calc
      ε = |b| * g ^ r * ρ := hερ.symm
      _ < |b| * g ^ r * t := mul_lt_mul_of_pos_left htρ hden
  exact absurd (hsmall τ hτ0 hτg) (not_lt_of_gt hbig)

/-- A clock below the ceiling ratio makes the same monomial smaller than `η`. -/
theorem monomial_small_on_lower_ratio {b g r ε η τ : ℝ} (hr : 0 < r) (hg : 0 < g)
    (hε : 0 < ε) (hη : 0 < η) (hbound : |b| * g ^ r ≤ ε)
    (hτ0 : 0 < τ) (hτ : τ < (η / ε) ^ r⁻¹ * g) : |b| * τ ^ r < η := by
  rcases eq_or_lt_of_le (abs_nonneg b) with hb | hb
  · rw [hb.symm, zero_mul]
    exact hη
  · have hθ : 0 < (η / ε) ^ r⁻¹ := smallness_ratio_pos hε hη
    have hτr : τ ^ r < ((η / ε) ^ r⁻¹ * g) ^ r :=
      Real.rpow_lt_rpow (le_of_lt hτ0) hτ hr
    have hfactor : ((η / ε) ^ r⁻¹ * g) ^ r =
        ((η / ε) ^ r⁻¹) ^ r * g ^ r :=
      Real.mul_rpow (le_of_lt hθ) (le_of_lt hg)
    have hθr : ((η / ε) ^ r⁻¹) ^ r = η / ε := by
      rw [← Real.rpow_mul (div_nonneg (le_of_lt hη) (le_of_lt hε)),
        inv_mul_cancel₀ hr.ne', Real.rpow_one]
    have hprod : |b| * τ ^ r < |b| * ((η / ε) ^ r⁻¹ * g) ^ r :=
      mul_lt_mul_of_pos_left hτr hb
    have hscale : |b| * ((η / ε) ^ r⁻¹ * g) ^ r = (η / ε) * (|b| * g ^ r) := by
      rw [hfactor, hθr]
      exact mul_left_comm |b| (η / ε) (g ^ r)
    have hle : (η / ε) * (|b| * g ^ r) ≤ η := by
      have hmul := mul_le_mul_of_nonneg_left hbound
        (div_nonneg (le_of_lt hη) (le_of_lt hε))
      rwa [div_mul_cancel₀ η hε.ne'] at hmul
    rw [hscale] at hprod
    exact lt_of_lt_of_le hprod hle

/-- A nonsmall value under the ceiling has its clock ratio in `[θ, 1)`. -/
theorem nonsmall_monomial_ratio {b g r ε η τ : ℝ} (hr : 0 < r) (hg : 0 < g)
    (hε : 0 < ε) (hη : 0 < η) (hτ0 : 0 < τ) (hτg : τ < g)
    (hbound : |b| * g ^ r ≤ ε) (hlow : η ≤ |b| * τ ^ r) :
    (η / ε) ^ r⁻¹ ≤ τ / g ∧ τ / g < 1 := by
  have hupper : τ / g < 1 := (div_lt_one hg).mpr hτg
  have hτr : 0 < τ ^ r := Real.rpow_pos_of_pos hτ0 r
  have hb : 0 < |b| := (mul_pos_iff_of_pos_right hτr).mp (lt_of_lt_of_le hη hlow)
  have hgr : 0 < g ^ r := Real.rpow_pos_of_pos hg r
  have hbg : 0 < |b| * g ^ r := mul_pos hb hgr
  have hquot : η / |b| ≤ τ ^ r := by
    apply (div_le_iff₀ hb).mpr
    simpa [mul_comm] using hlow
  have hassoc : (η / |b|) / g ^ r = η / (|b| * g ^ r) := div_div η |b| (g ^ r)
  have hstep : η / (|b| * g ^ r) ≤ τ ^ r / g ^ r := by
    rw [← hassoc]
    exact div_le_div_of_nonneg_right hquot (le_of_lt hgr)
  have hcompare : η / ε ≤ η / (|b| * g ^ r) :=
    div_le_div_of_nonneg_left (le_of_lt hη) hbg hbound
  have hpow : η / ε ≤ (τ / g) ^ r := by
    calc
      η / ε ≤ η / (|b| * g ^ r) := hcompare
      _ ≤ τ ^ r / g ^ r := hstep
      _ = (τ / g) ^ r := by rw [← Real.div_rpow (le_of_lt hτ0) (le_of_lt hg)]
  have hroot : (η / ε) ^ r⁻¹ ≤ ((τ / g) ^ r) ^ r⁻¹ :=
    Real.rpow_le_rpow (div_nonneg (le_of_lt hη) (le_of_lt hε)) hpow
      (le_of_lt (inv_pos.mpr hr))
  have hcancel : ((τ / g) ^ r) ^ r⁻¹ = τ / g := by
    rw [← Real.rpow_mul (div_nonneg (le_of_lt hτ0) (le_of_lt hg)),
      mul_inv_cancel₀ hr.ne', Real.rpow_one]
  exact ⟨by simpa [hcancel] using hroot, hupper⟩

theorem monomial_lower_band_split {b g r ε η τ : ℝ} (hr : 0 < r) (hg : 0 < g)
    (hε : 0 < ε) (hη : 0 < η) (hbound : |b| * g ^ r ≤ ε)
    (hτ0 : 0 < τ) (hτg : τ < g) :
    |b| * τ ^ r < η ∨ (η / ε) ^ r⁻¹ ≤ τ / g ∧ τ / g < 1 := by
  by_cases hητ : |b| * τ ^ r < η
  · exact Or.inl hητ
  · exact Or.inr (nonsmall_monomial_ratio hr hg hε hη hτ0 hτg hbound
      (le_of_not_gt hητ))

/-- Smallness above a positive floor passes to that floor when the power is negative. -/
theorem monomial_floor_endpoint_le {b f r ε : ℝ} (hr : r < 0) (hf : 0 < f)
    (hsmall : ∀ τ, f < τ → |b| * τ ^ r < ε) :
    |b| * f ^ r ≤ ε := by
  have htwice : f < 2 * f := by nlinarith
  have hε : 0 < ε :=
    lt_of_le_of_lt (mul_nonneg (abs_nonneg b) (Real.rpow_nonneg (le_of_lt (mul_pos (by norm_num) hf)) r))
      (hsmall _ htwice)
  by_contra hgt
  have hgt : ε < |b| * f ^ r := not_le.mp hgt
  have hfr : 0 < f ^ r := Real.rpow_pos_of_pos hf r
  have hb : 0 < |b| := (mul_pos_iff_of_pos_right hfr).mp (lt_trans hε hgt)
  have hden : 0 < |b| * f ^ r := mul_pos hb hfr
  set ρ : ℝ := ε / (|b| * f ^ r)
  have hρ1 : ρ < 1 := (div_lt_one hden).mpr hgt
  have hρ0 : 0 < ρ := div_pos hε hden
  have hinv : r⁻¹ < 0 := inv_neg''.mpr hr
  have hcap : 1 < ρ ^ r⁻¹ :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hρ0 hρ1 hinv
  set t : ℝ := (1 + ρ ^ r⁻¹) / 2
  have htwo : (0 : ℝ) < 2 := by norm_num
  have ht1 : 1 < t := by
    dsimp [t]
    have : (1 : ℝ) * 2 < 1 + ρ ^ r⁻¹ := by nlinarith
    exact (lt_div_iff₀ htwo).mpr this
  have htcap : t < ρ ^ r⁻¹ := by
    dsimp [t]
    have : 1 + ρ ^ r⁻¹ < ρ ^ r⁻¹ * 2 := by nlinarith
    exact (div_lt_iff₀ htwo).mpr this
  have ht0 : 0 < t := lt_trans zero_lt_one ht1
  set τ : ℝ := t * f with hτeq
  have hτf : f < τ := by
    rw [hτeq]
    nlinarith
  have htr : ρ < t ^ r := by
    have hcomp : t ^ (-r) < (ρ ^ r⁻¹) ^ (-r) :=
      Real.rpow_lt_rpow (le_of_lt ht0) htcap (neg_pos.mpr hr)
    have hright : (ρ ^ r⁻¹) ^ (-r) = ρ⁻¹ := by
      rw [← Real.rpow_mul (le_of_lt hρ0)]
      have : r⁻¹ * -r = -1 := by rw [mul_neg, inv_mul_cancel₀ (ne_of_lt hr)]
      rw [this, Real.rpow_neg_one]
    rw [hright] at hcomp
    have hflip : ρ < (t ^ (-r))⁻¹ := by
      have := (inv_lt_inv₀ (inv_pos.mpr hρ0) (Real.rpow_pos_of_pos ht0 (-r))).mpr hcomp
      simpa [inv_inv] using this
    rw [Real.rpow_neg (le_of_lt ht0), inv_inv] at hflip
    exact hflip
  have hερ : |b| * f ^ r * ρ = ε := by simpa [ρ] using mul_div_cancel₀ ε hden.ne'
  have hpow : τ ^ r = t ^ r * f ^ r := by
    rw [hτeq, Real.mul_rpow (le_of_lt ht0) (le_of_lt hf)]
  have hbig : ε < |b| * τ ^ r := by
    rw [hpow, mul_comm (t ^ r) (f ^ r), ← mul_assoc]
    calc
      ε = |b| * f ^ r * ρ := hερ.symm
      _ < |b| * f ^ r * t ^ r := mul_lt_mul_of_pos_left htr hden
  exact absurd (hsmall τ hτf) (not_lt_of_gt hbig)

/-- A clock above the floor ratio makes a negative power smaller than `η`. -/
theorem monomial_small_on_upper_ratio {b f r ε η τ : ℝ} (hr : r < 0) (hf : 0 < f)
    (hε : 0 < ε) (hη : 0 < η) (hbound : |b| * f ^ r ≤ ε)
    (hτ : (η / ε) ^ r⁻¹ * f < τ) : |b| * τ ^ r < η := by
  rcases eq_or_lt_of_le (abs_nonneg b) with hb | hb
  · rw [hb.symm, zero_mul]
    exact hη
  · have hθ : 0 < (η / ε) ^ r⁻¹ := smallness_ratio_pos hε hη
    have hfloor : 0 < (η / ε) ^ r⁻¹ * f := mul_pos hθ hf
    have hτr : τ ^ r < ((η / ε) ^ r⁻¹ * f) ^ r :=
      Real.rpow_lt_rpow_of_neg hfloor hτ hr
    have hfactor : ((η / ε) ^ r⁻¹ * f) ^ r =
        ((η / ε) ^ r⁻¹) ^ r * f ^ r :=
      Real.mul_rpow (le_of_lt hθ) (le_of_lt hf)
    have hθr : ((η / ε) ^ r⁻¹) ^ r = η / ε := by
      rw [← Real.rpow_mul (div_nonneg (le_of_lt hη) (le_of_lt hε)),
        inv_mul_cancel₀ (ne_of_lt hr), Real.rpow_one]
    have hprod : |b| * τ ^ r < |b| * ((η / ε) ^ r⁻¹ * f) ^ r :=
      mul_lt_mul_of_pos_left hτr hb
    have hscale : |b| * ((η / ε) ^ r⁻¹ * f) ^ r = (η / ε) * (|b| * f ^ r) := by
      rw [hfactor, hθr]
      exact mul_left_comm |b| (η / ε) (f ^ r)
    have hle : (η / ε) * (|b| * f ^ r) ≤ η := by
      have hmul := mul_le_mul_of_nonneg_left hbound
        (div_nonneg (le_of_lt hη) (le_of_lt hε))
      rwa [div_mul_cancel₀ η hε.ne'] at hmul
    rw [hscale] at hprod
    exact lt_of_lt_of_le hprod hle

/-- A nonsmall negative power above the floor has clock ratio in `(1, Θ]`. -/
theorem nonsmall_monomial_floor_ratio {b f r ε η τ : ℝ} (hr : r < 0) (hf : 0 < f)
    (hε : 0 < ε) (hη : 0 < η) (hτf : f < τ)
    (hbound : |b| * f ^ r ≤ ε) (hlow : η ≤ |b| * τ ^ r) :
    1 < τ / f ∧ τ / f ≤ (η / ε) ^ r⁻¹ := by
  have hlower : 1 < τ / f := (one_lt_div hf).mpr hτf
  have hτ0 : 0 < τ := lt_trans hf hτf
  have hτr : 0 < τ ^ r := Real.rpow_pos_of_pos hτ0 r
  have hb : 0 < |b| := (mul_pos_iff_of_pos_right hτr).mp (lt_of_lt_of_le hη hlow)
  have hfr : 0 < f ^ r := Real.rpow_pos_of_pos hf r
  have hbf : 0 < |b| * f ^ r := mul_pos hb hfr
  have hquot : η / |b| ≤ τ ^ r := by
    apply (div_le_iff₀ hb).mpr
    simpa [mul_comm] using hlow
  have hassoc : (η / |b|) / f ^ r = η / (|b| * f ^ r) := div_div η |b| (f ^ r)
  have hstep : η / (|b| * f ^ r) ≤ τ ^ r / f ^ r := by
    rw [← hassoc]
    exact div_le_div_of_nonneg_right hquot (le_of_lt hfr)
  have hcompare : η / ε ≤ η / (|b| * f ^ r) :=
    div_le_div_of_nonneg_left (le_of_lt hη) hbf hbound
  have hpow : η / ε ≤ (τ / f) ^ r := by
    calc
      η / ε ≤ η / (|b| * f ^ r) := hcompare
      _ ≤ τ ^ r / f ^ r := hstep
      _ = (τ / f) ^ r := by rw [← Real.div_rpow (le_of_lt hτ0) (le_of_lt hf)]
  exact ⟨hlower,
    (Real.le_rpow_inv_iff_of_neg (div_pos hτ0 hf) (div_pos hη hε) hr).mpr hpow⟩

theorem monomial_upper_band_split {b f r ε η τ : ℝ} (hr : r < 0) (hf : 0 < f)
    (hε : 0 < ε) (hη : 0 < η) (hbound : |b| * f ^ r ≤ ε) (hτf : f < τ) :
    |b| * τ ^ r < η ∨ 1 < τ / f ∧ τ / f ≤ (η / ε) ^ r⁻¹ := by
  by_cases hητ : |b| * τ ^ r < η
  · exact Or.inl hητ
  · exact Or.inr (nonsmall_monomial_floor_ratio hr hf hε hη hτf hbound
      (le_of_not_gt hητ))

/-- A positive power bounded for every large clock has coefficient zero. -/
theorem monomial_vanish_of_no_ceiling {b f r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hsmall : ∀ τ, f < τ → |b| * τ ^ r < ε) : b = 0 := by
  by_contra hb
  have hb0 : 0 < |b| := abs_pos.mpr hb
  set θ : ℝ := (ε / |b|) ^ r⁻¹
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (div_pos hε hb0) _
  have hθr : θ ^ r = ε / |b| := by
    rw [← Real.rpow_mul (div_nonneg (le_of_lt hε) (le_of_lt hb0)),
      inv_mul_cancel₀ hr.ne', Real.rpow_one]
  set τ : ℝ := θ + |f| + 1
  have hτf : f < τ := by
    have habs : f ≤ |f| := le_abs_self f
    linarith [hθ0]
  have hτθ : θ < τ := by
    have habs : 0 ≤ |f| := abs_nonneg f
    linarith
  have hτr : θ ^ r < τ ^ r := Real.rpow_lt_rpow (le_of_lt hθ0) hτθ hr
  have hquot : ε / |b| < τ ^ r := by simpa [hθr] using hτr
  have hbig : ε < |b| * τ ^ r := by
    have := (div_lt_iff₀ hb0).mp hquot
    simpa [mul_comm] using this
  exact not_lt_of_gt hbig (hsmall τ hτf)

/-- A negative power bounded for every small positive clock has coefficient zero. -/
theorem monomial_vanish_of_no_floor {b g r ε : ℝ} (hr : r < 0) (hg : 0 < g) (hε : 0 < ε)
    (hsmall : ∀ τ, 0 < τ → τ < g → |b| * τ ^ r < ε) : b = 0 := by
  by_contra hb
  have hb0 : 0 < |b| := abs_pos.mpr hb
  set θ : ℝ := (ε / |b|) ^ r⁻¹
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (div_pos hε hb0) _
  have hθr : θ ^ r = ε / |b| := by
    rw [← Real.rpow_mul (div_nonneg (le_of_lt hε) (le_of_lt hb0)),
      inv_mul_cancel₀ (ne_of_lt hr), Real.rpow_one]
  set τ : ℝ := min θ g / 2
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hmin : 0 < min θ g := lt_min hθ0 hg
  have hτ0 : 0 < τ := div_pos hmin htwo
  have hτg : τ < g := by
    have hhalf : g / 2 < g := by linarith
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (min_le_right θ g) (le_of_lt htwo)) hhalf
  have hτθ : τ < θ := by
    have hhalf : θ / 2 < θ := by linarith
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_right (min_le_left θ g) (le_of_lt htwo)) hhalf
  have hτr : θ ^ r < τ ^ r := Real.rpow_lt_rpow_of_neg hτ0 hτθ hr
  have hquot : ε / |b| < τ ^ r := by simpa [hθr] using hτr
  have hbig : ε < |b| * τ ^ r := by
    have := (div_lt_iff₀ hb0).mp hquot
    simpa [mul_comm] using this
  exact not_lt_of_gt hbig (hsmall τ hτ0 hτg)

/-- Arbitrarily large realized clocks force a positive-power coefficient to vanish. -/
theorem monomial_vanish_of_large_values {b r ε : ℝ} (hr : 0 < r)
    (hsmall : ∀ M : ℝ, ∃ τ, M < τ ∧ |b| * τ ^ r < ε) : b = 0 := by
  by_contra hb
  have hb0 : 0 < |b| := abs_pos.mpr hb
  obtain ⟨τ0, hτ0, hsmall0⟩ := hsmall 0
  have hε : 0 < ε :=
    lt_of_le_of_lt (mul_nonneg (abs_nonneg b) (Real.rpow_nonneg (le_of_lt hτ0) r)) hsmall0
  set θ : ℝ := (ε / |b|) ^ r⁻¹
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (div_pos hε hb0) _
  have hθr : θ ^ r = ε / |b| := by
    rw [← Real.rpow_mul (div_nonneg (le_of_lt hε) (le_of_lt hb0)),
      inv_mul_cancel₀ hr.ne', Real.rpow_one]
  obtain ⟨τ, hτθ, hsmallτ⟩ := hsmall θ
  have hτr : θ ^ r < τ ^ r := Real.rpow_lt_rpow (le_of_lt hθ0) hτθ hr
  have hbig : ε < |b| * τ ^ r := by
    have hquot : ε / |b| < τ ^ r := by simpa [hθr] using hτr
    have := (div_lt_iff₀ hb0).mp hquot
    simpa [mul_comm] using this
  exact not_lt_of_gt hbig hsmallτ

/-- Arbitrarily small positive clocks force a negative-power coefficient to vanish. -/
theorem monomial_vanish_of_small_values {b r ε : ℝ} (hr : r < 0) (hε : 0 < ε)
    (hsmall : ∀ δ, 0 < δ → ∃ τ, 0 < τ ∧ τ < δ ∧ |b| * τ ^ r < ε) : b = 0 := by
  by_contra hb
  have hb0 : 0 < |b| := abs_pos.mpr hb
  set θ : ℝ := (ε / |b|) ^ r⁻¹
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos (div_pos hε hb0) _
  have hθr : θ ^ r = ε / |b| := by
    rw [← Real.rpow_mul (div_nonneg (le_of_lt hε) (le_of_lt hb0)),
      inv_mul_cancel₀ (ne_of_lt hr), Real.rpow_one]
  obtain ⟨τ, hτ0, hτθ, hsmallτ⟩ := hsmall θ hθ0
  have hτr : θ ^ r < τ ^ r := Real.rpow_lt_rpow_of_neg hτ0 hτθ hr
  have hbig : ε < |b| * τ ^ r := by
    have hquot : ε / |b| < τ ^ r := by simpa [hθr] using hτr
    have := (div_lt_iff₀ hb0).mp hquot
    simpa [mul_comm] using this
  exact not_lt_of_gt hbig hsmallτ

/-- Smallness at clocks approaching a positive ceiling passes to that ceiling. -/
theorem monomial_endpoint_le_of_approaching {b g r ε : ℝ} (hr : 0 < r) (hg : 0 < g)
    (happroach : ∀ δ, 0 < δ → ∃ τ, g - δ < τ ∧ τ ≤ g ∧ |b| * τ ^ r < ε) :
    |b| * g ^ r ≤ ε := by
  obtain ⟨τ0, hτ0lo, _, hτ0⟩ := happroach (g / 2) (by linarith)
  have hτ00 : 0 < τ0 := by linarith
  have hε : 0 < ε :=
    lt_of_le_of_lt (mul_nonneg (abs_nonneg b) (Real.rpow_nonneg (le_of_lt hτ00) r)) hτ0
  by_contra hgt
  have hgt : ε < |b| * g ^ r := not_le.mp hgt
  have hgr : 0 < g ^ r := Real.rpow_pos_of_pos hg r
  have hb : 0 < |b| := (mul_pos_iff_of_pos_right hgr).mp (lt_trans hε hgt)
  have hden : 0 < |b| * g ^ r := mul_pos hb hgr
  set ρ : ℝ := ε / (|b| * g ^ r)
  have hρ1 : ρ < 1 := (div_lt_one hden).mpr hgt
  have hρ0 : 0 < ρ := div_pos hε hden
  set θ : ℝ := ρ ^ r⁻¹
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hρ0 _
  have hθ1 : θ < 1 := Real.rpow_lt_one (le_of_lt hρ0) hρ1 (inv_pos.mpr hr)
  have hθr : θ ^ r = ρ := by
    rw [← Real.rpow_mul (le_of_lt hρ0), inv_mul_cancel₀ hr.ne', Real.rpow_one]
  have hδ : 0 < g - g * θ := by nlinarith
  obtain ⟨τ, hτlo, _, hsmall⟩ := happroach (g - g * θ) hδ
  have hτθ : g * θ < τ := by
    have : g - (g - g * θ) = g * θ := by ring
    linarith
  have hτ0 : 0 < τ := lt_trans (mul_pos hg hθ0) hτθ
  have hcomp : (g * θ) ^ r < τ ^ r := Real.rpow_lt_rpow (le_of_lt (mul_pos hg hθ0)) hτθ hr
  have hfactor : (g * θ) ^ r = g ^ r * ρ := by
    rw [Real.mul_rpow (le_of_lt hg) (le_of_lt hθ0), hθr, mul_comm]
  have hερ : |b| * g ^ r * ρ = ε := by simpa [ρ] using mul_div_cancel₀ ε hden.ne'
  have hbig : ε < |b| * τ ^ r := by
    rw [hfactor] at hcomp
    calc
      ε = |b| * g ^ r * ρ := hερ.symm
      _ = |b| * (g ^ r * ρ) := by rw [mul_assoc]
      _ < |b| * τ ^ r := mul_lt_mul_of_pos_left hcomp hb
  exact not_lt_of_gt hbig hsmall

/-- Smallness at clocks approaching a positive floor passes to that floor. -/
theorem monomial_floor_endpoint_le_of_approaching {b f r ε : ℝ} (hr : r < 0) (hf : 0 < f)
    (happroach : ∀ δ, 0 < δ → ∃ τ, f ≤ τ ∧ τ < f + δ ∧ |b| * τ ^ r < ε) :
    |b| * f ^ r ≤ ε := by
  obtain ⟨τ0, hτ0lo, _, hτ0⟩ := happroach 1 (by norm_num)
  have hτ00 : 0 < τ0 := lt_of_lt_of_le hf hτ0lo
  have hε : 0 < ε :=
    lt_of_le_of_lt (mul_nonneg (abs_nonneg b) (Real.rpow_nonneg (le_of_lt hτ00) r)) hτ0
  by_contra hgt
  have hgt : ε < |b| * f ^ r := not_le.mp hgt
  have hfr : 0 < f ^ r := Real.rpow_pos_of_pos hf r
  have hb : 0 < |b| := (mul_pos_iff_of_pos_right hfr).mp (lt_trans hε hgt)
  have hden : 0 < |b| * f ^ r := mul_pos hb hfr
  set ρ : ℝ := ε / (|b| * f ^ r)
  have hρ1 : ρ < 1 := (div_lt_one hden).mpr hgt
  have hρ0 : 0 < ρ := div_pos hε hden
  have hinv : r⁻¹ < 0 := inv_neg''.mpr hr
  have hcap : 1 < ρ ^ r⁻¹ := Real.one_lt_rpow_of_pos_of_lt_one_of_neg hρ0 hρ1 hinv
  set θ : ℝ := ρ ^ r⁻¹
  have hθr : θ ^ r = ρ := by
    rw [← Real.rpow_mul (le_of_lt hρ0), inv_mul_cancel₀ (ne_of_lt hr), Real.rpow_one]
  have hδ : 0 < f * θ - f := by nlinarith
  obtain ⟨τ, hτlo, hτhi, hsmall⟩ := happroach (f * θ - f) hδ
  have hτcap : τ < θ * f := by
    have : f + (f * θ - f) = θ * f := by ring
    linarith
  have hratio : τ / f < θ := (div_lt_iff₀ hf).mpr hτcap
  have hpos : 0 < τ / f := div_pos (lt_of_lt_of_le hf hτlo) hf
  have hτρ : θ ^ r < (τ / f) ^ r := Real.rpow_lt_rpow_of_neg hpos hratio hr
  have hpow : |b| * τ ^ r = |b| * f ^ r * (τ / f) ^ r := by
    have hτpos : 0 ≤ τ / f :=
      div_nonneg (le_trans (le_of_lt hf) hτlo) (le_of_lt hf)
    calc
      |b| * τ ^ r = |b| * (τ / f * f) ^ r := by rw [div_mul_cancel₀ τ hf.ne']
      _ = |b| * ((τ / f) ^ r * f ^ r) := by
        rw [Real.mul_rpow hτpos (le_of_lt hf)]
      _ = |b| * (f ^ r * (τ / f) ^ r) := by rw [mul_comm ((τ / f) ^ r) (f ^ r)]
      _ = |b| * f ^ r * (τ / f) ^ r := by rw [mul_assoc]
  have hερ : |b| * f ^ r * ρ = ε := by simpa [ρ] using mul_div_cancel₀ ε hden.ne'
  have hbig : ε < |b| * τ ^ r := by
    rw [hpow]
    calc
      ε = |b| * f ^ r * ρ := hερ.symm
      _ = |b| * f ^ r * θ ^ r := by rw [hθr]
      _ < |b| * f ^ r * (τ / f) ^ r := mul_lt_mul_of_pos_left hτρ hden
  exact absurd hsmall (not_lt_of_gt hbig)

variable {d a : ℕ} {A : PolynomialFieldFamily d a}

def ratioClockRegion (P : ScalarIdentityPiece A) (B : Set (Space a))
    (g : Space a → ℝ) (lo hi : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ (fun i => x (Fin.castAdd 2 i)) ∈ B ∧
    lo * g (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).1 ∧
    (P.coordinate x).1 < hi * g (fun i => x (Fin.castAdd 2 i))}

theorem ratioClockRegion_definable (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {g : Space a → ℝ} (hg : GloballySubanalyticOn B g) (lo hi : ℝ) :
    GloballySubanalytic (ratioClockRegion P B g lo hi) := by
  let params : Space (a + 2) → Space a := fun x i => x (Fin.castAdd 2 i)
  let U : Set (Space (a + 2)) := {x | x ∈ P.region ∧ params x ∈ B}
  have hB := globallySubanalyticOn_domain hg
  have hbase := hB.polynomialPreimage (fun i => MvPolynomial.X (Fin.castAdd 2 i))
  simp only [MvPolynomial.eval_X] at hbase
  have hU : GloballySubanalytic U := by
    convert P.region_definable.inter hbase using 1
    ext x
    simp only [U, params, mem_inter_iff, mem_ofPred_eq]
  have hpull := globallySubanalyticOn_polynomial_preimage hg
    (fun i => MvPolynomial.X (Fin.castAdd 2 i))
  simp only [MvPolynomial.eval_X] at hpull
  have hgU : GloballySubanalyticOn U (fun x => g (params x)) :=
    globallySubanalyticOn_mono hpull hU (fun _ hx => hx.2)
  have hscale (c : ℝ) : GloballySubanalyticOn U (fun x => c * g (params x)) := by
    have h := globallySubanalyticOn_polynomial_operation hU
      (fun _ : Fin 1 => fun x => g (params x)) (fun _ => hgU)
      (MvPolynomial.C c * MvPolynomial.X 0)
    simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using h
  have hclock : GloballySubanalyticOn U (fun x => (P.coordinate x).1) := by
    simpa using globallySubanalyticOn_mono (P.coordinate_definable 0) hU (fun _ hx => hx.1)
  have h := (globallySubanalytic_lt (hscale lo) hclock).inter
    (globallySubanalytic_lt hclock (hscale hi))
  convert h using 1
  ext x
  simp only [ratioClockRegion, U, params, mem_ofPred_eq, mem_inter_iff]
  tauto

theorem ratioClockRegion_fiber_open (P : ScalarIdentityPiece A) (B : Set (Space a))
    (g : Space a → ℝ) (lo hi : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ ratioClockRegion P B g lo hi} := by
  by_cases hp : p ∈ B
  · have hc : ContinuousOn
        (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
        {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
      fun z hz => (P.coordinate_analytic p z hz).continuousAt.fst.continuousWithinAt
    have h := hc.isOpen_inter_preimage (P.region_fiber_open p)
      (isOpen_Ioo (a := lo * g p) (b := hi * g p))
    convert h using 1
    ext z
    simp only [ratioClockRegion, mem_ofPred_eq, Fin.append_left, hp, true_and,
      mem_inter_iff, mem_preimage, mem_Ioo]
  · convert (isOpen_empty : IsOpen (∅ : Set Plane)) using 1
    ext z
    simp only [ratioClockRegion, mem_ofPred_eq, Fin.append_left, hp, false_and,
      and_false, mem_empty_iff_false]

def ratioClockPiece (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {g : Space a → ℝ} (hg : GloballySubanalyticOn B g) (lo hi : ℝ) :
    ScalarIdentityPiece A :=
  restrictScalarPiece P (ratioClockRegion P B g lo hi) (fun _ hx => hx.1)
    (ratioClockRegion_fiber_open P B g lo hi)
    (ratioClockRegion_definable P hg lo hi)

theorem ratioClockPiece_monomial_lt (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {g : Space a → ℝ} (hg : GloballySubanalyticOn B g) (b : Space a → ℝ)
    {r ε η : ℝ} (hr : 0 < r) (hε : 0 < ε) (hη : 0 < η)
    (hendpoint : ∀ p ∈ B, |b p| * g p ^ r ≤ ε) (x : Space (a + 2))
    (hx : x ∈ (ratioClockPiece P hg 0 ((η / ε) ^ r⁻¹)).region) :
    |b (fun i => x (Fin.castAdd 2 i))| * (P.coordinate x).1 ^ r < η := by
  have hτ0 : 0 < (P.coordinate x).1 := P.positive_clock x hx.1
  have hg0 : 0 < g (fun i => x (Fin.castAdd 2 i)) := by
    have hθ : 0 < (η / ε) ^ r⁻¹ := smallness_ratio_pos hε hη
    exact pos_of_mul_pos_right (lt_trans hτ0 hx.2.2.2) (le_of_lt hθ)
  exact monomial_small_on_lower_ratio hr hg0 hε hη
    (hendpoint _ hx.2.1) hτ0 hx.2.2.2

theorem scaledCeiling_definable {a : ℕ} {B : Set (Space a)} {g : Space a → ℝ}
    (hg : GloballySubanalyticOn B g) (k : ℝ) :
    GloballySubanalyticOn B (fun p => k * g p) := by
  have h := globallySubanalyticOn_polynomial_operation (globallySubanalyticOn_domain hg)
    (fun _ : Fin 1 => g) (fun _ => hg) (MvPolynomial.C k * MvPolynomial.X 0)
  simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using h

/-- Relative contact charts whose baselines are multiples of the ceiling.
The new clock exponent is `1`, and the bin count is the only datum that
depends on the ratio threshold. -/
theorem exists_ceiling_contact_cover (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {g : Space a → ℝ} (hg : GloballySubanalyticOn B g)
    (hgp : ∀ p ∈ B, 0 < g p) {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) ∈ B →
        θ ≤ (P.coordinate x).1 / g (fun i => x (Fin.castAdd 2 i)) →
        (P.coordinate x).1 / g (fun i => x (Fin.castAdd 2 i)) < 1 →
        ∃ i, x ∈ (contactClockPiece P (scaledCeiling_definable hg (k i)) ρ).region := by
  obtain ⟨q, k, hk, hcover⟩ := exists_contact_baselines (lo := θ) (hi := 1) hθ hρ
  refine ⟨q, k, hk, fun x hx hp hlo hhi => ?_⟩
  have hg0 := hgp _ hp
  obtain ⟨i, hi⟩ := hcover _
    (show (P.coordinate x).1 / g (fun j => x (Fin.castAdd 2 j)) ∈ Icc θ 1 from
      ⟨hlo, le_of_lt hhi⟩)
  refine ⟨i, hx, hp, ?_, ?_⟩
  · exact (lt_div_iff₀ hg0).mp hi.1
  · have hright : (P.coordinate x).1 < (1 + ρ) * k i * g (fun j => x (Fin.castAdd 2 j)) :=
      (div_lt_iff₀ hg0).mp hi.2
    simpa [mul_assoc] using hright

/-- The same contact cover, including the ceiling ratio `1`. -/
theorem exists_ceiling_contact_cover_le (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {g : Space a → ℝ} (hg : GloballySubanalyticOn B g)
    (hgp : ∀ p ∈ B, 0 < g p) {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) ∈ B →
        θ ≤ (P.coordinate x).1 / g (fun i => x (Fin.castAdd 2 i)) →
        (P.coordinate x).1 / g (fun i => x (Fin.castAdd 2 i)) ≤ 1 →
        ∃ i, x ∈ (contactClockPiece P (scaledCeiling_definable hg (k i)) ρ).region := by
  obtain ⟨q, k, hk, hcover⟩ := exists_contact_baselines (lo := θ) (hi := 1) hθ hρ
  refine ⟨q, k, hk, fun x hx hp hlo hhi => ?_⟩
  have hg0 := hgp _ hp
  obtain ⟨i, hi⟩ := hcover _
    (show (P.coordinate x).1 / g (fun j => x (Fin.castAdd 2 j)) ∈ Icc θ 1 from ⟨hlo, hhi⟩)
  refine ⟨i, hx, hp, ?_, ?_⟩
  · exact (lt_div_iff₀ hg0).mp hi.1
  · have hright : (P.coordinate x).1 < (1 + ρ) * k i * g (fun j => x (Fin.castAdd 2 j)) :=
      (div_lt_iff₀ hg0).mp hi.2
    simpa [mul_assoc] using hright

theorem ceiling_contact_small_argument (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {g : Space a → ℝ} (hg : GloballySubanalyticOn B g) (hgp : ∀ p ∈ B, 0 < g p)
    {k ρ : ℝ} (hk : 0 < k) (x : Space (a + 2))
    (hx : x ∈ (contactClockPiece P (scaledCeiling_definable hg k) ρ).region) :
    0 < ((contactClockPiece P (scaledCeiling_definable hg k) ρ).coordinate x).1 /
      (k * g (fun i => x (Fin.castAdd 2 i))) ∧
      ((contactClockPiece P (scaledCeiling_definable hg k) ρ).coordinate x).1 /
        (k * g (fun i => x (Fin.castAdd 2 i))) < ρ :=
  contactClockPiece_small_argument P (scaledCeiling_definable hg k)
    (fun p hp => mul_pos hk (hgp p hp)) ρ x hx

/-- The large-clock side of a negative power: every clock above `lo * f`. -/
def upperClockRegion (P : ScalarIdentityPiece A) (B : Set (Space a))
    (f : Space a → ℝ) (lo : ℝ) : Set (Space (a + 2)) :=
  {x | x ∈ P.region ∧ (fun i => x (Fin.castAdd 2 i)) ∈ B ∧
    lo * f (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).1}

theorem upperClockRegion_definable (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {f : Space a → ℝ} (hf : GloballySubanalyticOn B f) (lo : ℝ) :
    GloballySubanalytic (upperClockRegion P B f lo) := by
  let params : Space (a + 2) → Space a := fun x i => x (Fin.castAdd 2 i)
  let U : Set (Space (a + 2)) := {x | x ∈ P.region ∧ params x ∈ B}
  have hB := globallySubanalyticOn_domain hf
  have hbase := hB.polynomialPreimage (fun i => MvPolynomial.X (Fin.castAdd 2 i))
  simp only [MvPolynomial.eval_X] at hbase
  have hU : GloballySubanalytic U := by
    convert P.region_definable.inter hbase using 1
    ext x
    simp only [U, params, mem_inter_iff, mem_ofPred_eq]
  have hpull := globallySubanalyticOn_polynomial_preimage hf
    (fun i => MvPolynomial.X (Fin.castAdd 2 i))
  simp only [MvPolynomial.eval_X] at hpull
  have hfU : GloballySubanalyticOn U (fun x => f (params x)) :=
    globallySubanalyticOn_mono hpull hU (fun _ hx => hx.2)
  have hscale : GloballySubanalyticOn U (fun x => lo * f (params x)) := by
    have h := globallySubanalyticOn_polynomial_operation hU
      (fun _ : Fin 1 => fun x => f (params x)) (fun _ => hfU)
      (MvPolynomial.C lo * MvPolynomial.X 0)
    simpa only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] using h
  have hclock : GloballySubanalyticOn U (fun x => (P.coordinate x).1) := by
    simpa using globallySubanalyticOn_mono (P.coordinate_definable 0) hU (fun _ hx => hx.1)
  have h := globallySubanalytic_lt hscale hclock
  convert h using 1
  ext x
  simp only [upperClockRegion, U, params, mem_ofPred_eq]
  tauto

theorem upperClockRegion_fiber_open (P : ScalarIdentityPiece A) (B : Set (Space a))
    (f : Space a → ℝ) (lo : ℝ) (p : Space a) :
    IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ upperClockRegion P B f lo} := by
  by_cases hp : p ∈ B
  · have hc : ContinuousOn
        (fun z : Plane => (P.coordinate (Fin.append p (planeCoordinates z))).1)
        {z | Fin.append p (planeCoordinates z) ∈ P.region} :=
      fun z hz => (P.coordinate_analytic p z hz).continuousAt.fst.continuousWithinAt
    have h := hc.isOpen_inter_preimage (P.region_fiber_open p)
      (isOpen_Ioi (a := lo * f p))
    convert h using 1
    ext z
    simp only [upperClockRegion, mem_ofPred_eq, Fin.append_left, hp, true_and,
      mem_inter_iff, mem_preimage, mem_Ioi]
  · convert (isOpen_empty : IsOpen (∅ : Set Plane)) using 1
    ext z
    simp only [upperClockRegion, mem_ofPred_eq, Fin.append_left, hp, false_and,
      and_false, mem_empty_iff_false]

def upperClockPiece (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {f : Space a → ℝ} (hf : GloballySubanalyticOn B f) (lo : ℝ) :
    ScalarIdentityPiece A :=
  restrictScalarPiece P (upperClockRegion P B f lo) (fun _ hx => hx.1)
    (upperClockRegion_fiber_open P B f lo)
    (upperClockRegion_definable P hf lo)

theorem upperClockPiece_monomial_lt (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {f : Space a → ℝ} (hf : GloballySubanalyticOn B f)
    (hfp : ∀ p ∈ B, 0 < f p) (b : Space a → ℝ)
    {r ε η : ℝ} (hr : r < 0) (hε : 0 < ε) (hη : 0 < η)
    (hendpoint : ∀ p ∈ B, |b p| * f p ^ r ≤ ε) (x : Space (a + 2))
    (hx : x ∈ (upperClockPiece P hf ((η / ε) ^ r⁻¹)).region) :
    |b (fun i => x (Fin.castAdd 2 i))| * (P.coordinate x).1 ^ r < η :=
  monomial_small_on_upper_ratio hr (hfp _ hx.2.1) hε hη
    (hendpoint _ hx.2.1) hx.2.2

/-- Relative contact charts on ratios in `(1, θ]`. Baselines are multiples
of the floor, and the new clock exponent is `1`. -/
theorem exists_floor_contact_cover (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {f : Space a → ℝ} (hf : GloballySubanalyticOn B f)
    (hfp : ∀ p ∈ B, 0 < f p) {θ ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) ∈ B →
        1 < (P.coordinate x).1 / f (fun i => x (Fin.castAdd 2 i)) →
        (P.coordinate x).1 / f (fun i => x (Fin.castAdd 2 i)) ≤ θ →
        ∃ i, x ∈ (contactClockPiece P (scaledCeiling_definable hf (k i)) ρ).region := by
  obtain ⟨q, k, hk, hcover⟩ := exists_contact_baselines (lo := 1) (hi := θ) one_pos hρ
  refine ⟨q, k, hk, fun x hx hp hlo hhi => ?_⟩
  have hf0 := hfp _ hp
  obtain ⟨i, hi⟩ := hcover _
    (show (P.coordinate x).1 / f (fun j => x (Fin.castAdd 2 j)) ∈ Icc 1 θ from
      ⟨le_of_lt hlo, hhi⟩)
  refine ⟨i, hx, hp, ?_, ?_⟩
  · exact (lt_div_iff₀ hf0).mp hi.1
  · have hright : (P.coordinate x).1 < (1 + ρ) * k i * f (fun j => x (Fin.castAdd 2 j)) :=
      (div_lt_iff₀ hf0).mp hi.2
    simpa [mul_assoc] using hright

/-- Above a positive floor, a negative power is either already below `η`
or it lies on one of finitely many contact charts of exponent `1`. -/
theorem floor_clock_split (P : ScalarIdentityPiece A) {B : Set (Space a)}
    {f : Space a → ℝ} (hf : GloballySubanalyticOn B f)
    (hfp : ∀ p ∈ B, 0 < f p) (b : Space a → ℝ)
    {r ε η ρ : ℝ} (hr : r < 0) (hε : 0 < ε) (hη : 0 < η) (hρ : 0 < ρ)
    (hendpoint : ∀ p ∈ B, |b p| * f p ^ r ≤ ε) :
    ∃ q : ℕ, ∃ k : Fin q → ℝ, (∀ i, 0 < k i) ∧
      ∀ x ∈ P.region, (fun i => x (Fin.castAdd 2 i)) ∈ B →
        f (fun i => x (Fin.castAdd 2 i)) < (P.coordinate x).1 →
        |b (fun i => x (Fin.castAdd 2 i))| * (P.coordinate x).1 ^ r < η ∨
          ∃ i, x ∈ (contactClockPiece P (scaledCeiling_definable hf (k i)) ρ).region := by
  obtain ⟨q, k, hk, hcover⟩ := exists_floor_contact_cover P hf hfp
    (θ := (η / ε) ^ r⁻¹) hρ
  refine ⟨q, k, hk, fun x hx hp hτf => ?_⟩
  rcases monomial_upper_band_split hr (hfp _ hp) hε hη (hendpoint _ hp) hτf with
    hsmall | hratio
  · exact Or.inl hsmall
  · exact Or.inr (hcover x hx hp hratio.1 hratio.2)

#print axioms monomial_endpoint_le
#print axioms monomial_floor_endpoint_le
#print axioms monomial_small_on_lower_ratio
#print axioms nonsmall_monomial_ratio
#print axioms ratioClockPiece
#print axioms ratioClockPiece_monomial_lt
#print axioms exists_ceiling_contact_cover
#print axioms ceiling_contact_small_argument
#print axioms monomial_small_on_upper_ratio
#print axioms nonsmall_monomial_floor_ratio
#print axioms upperClockPiece
#print axioms upperClockPiece_monomial_lt
#print axioms exists_floor_contact_cover
#print axioms floor_clock_split
#print axioms monomial_vanish_of_no_ceiling
#print axioms monomial_vanish_of_no_floor
#print axioms monomial_vanish_of_large_values
#print axioms monomial_vanish_of_small_values
#print axioms monomial_endpoint_le_of_approaching
#print axioms monomial_floor_endpoint_le_of_approaching
#print axioms exists_ceiling_contact_cover_le

end Hilbert16.TerminalModels
