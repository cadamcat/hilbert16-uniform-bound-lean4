import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! # Summability of the fiber error majorants -/

noncomputable section

namespace Hilbert16.AdditiveA

private theorem summable_shifted_rpow_mul_geometric {a q : ℝ} (_ha : 0 ≤ a)
    (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun m : ℕ => ((m : ℝ) + 6) ^ a * q ^ m) := by
  let k : ℕ := Nat.ceil a
  have hak : a ≤ (k : ℝ) := by
    dsimp [k]
    exact Nat.le_ceil a
  have hqnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq]
    exact hq1
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ k * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hqnorm
  have hshift : Summable (fun m : ℕ => ((m : ℝ) + 6) ^ k * q ^ (m + 6)) := by
    have h := hbase.comp_injective (i := fun m : ℕ => m + 6) (by
      intro m n hmn
      exact Nat.add_right_cancel hmn)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h
  have hscaled : Summable (fun m : ℕ => (q ^ 6)⁻¹ * (((m : ℝ) + 6) ^ k * q ^ (m + 6))) :=
    hshift.mul_left ((q ^ 6)⁻¹)
  have hnat : Summable (fun m : ℕ => ((m : ℝ) + 6) ^ k * q ^ m) := by
    have hfun : (fun m : ℕ => ((m : ℝ) + 6) ^ k * q ^ m) =
        (fun m : ℕ => (q ^ 6)⁻¹ * (((m : ℝ) + 6) ^ k * q ^ (m + 6))) := by
      funext m
      rw [pow_add]
      field_simp [ne_of_gt hq]
    rw [hfun]
    exact hscaled
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_) hnat
  have hx : 1 ≤ (m : ℝ) + 6 := by nlinarith
  have hp : ((m : ℝ) + 6) ^ a ≤ ((m : ℝ) + 6) ^ k := by
    rw [← Real.rpow_natCast ((m : ℝ) + 6) k]
    exact Real.rpow_le_rpow_of_exponent_le hx hak
  exact mul_le_mul_of_nonneg_right hp (pow_nonneg hq.le _)

/- Proof sketch. Split the sum. First part: `r₁ / r₁ ^ (m+2) * r ^ (m+2) = r₁ * (r / r₁) ^ 2 *
(r / r₁) ^ m` and `(4 (m + 6) Λ) ^ WD = (4 Λ) ^ WD * (m + 6) ^ WD` (`Real.mul_rpow`), so it is a
constant times `(m + 6) ^ WD * (r / r₁) ^ m` with `r / r₁ ≤ 1 / 2`: `summable_poly_geometric`.
Second part: `r ^ (m+2) ≤ exp ((m + 2) * max 0 (log rL))` (`r ≤ rL`, `Real.exp_log`,
`Real.log_le_log`), and `(5/4) * 4 (m + 6) Λ ≥ 60 (m + 6) + (m + 2) max 0 (log rL)` from
`Λ ≥ 12 + max 0 (log rL)`; so the term is at most `c₂ * exp (-60) ^ m`, summable
(`summable_geometric_of_lt_one`, `Summable.of_nonneg_of_le`). -/
/-- The fiber error majorants are summable against the powers of the fiber
radius. -/
theorem fiber_majorant_summable {c₁ c₂ r r₁ rL Λ WD : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hr : 0 < r) (hrr : r ≤ r₁ / 2) (hrL : r ≤ rL) (hΛ : 12 + max 0 (Real.log rL) ≤ Λ)
    (hWD : 0 ≤ WD) :
    Summable (fun m : ℕ => (c₁ * (r₁ / r₁ ^ (m + 2)) * (4 * ((m : ℝ) + 6) * Λ) ^ WD +
      c₂ * Real.exp (-(5 / 4) * (4 * ((m : ℝ) + 6) * Λ))) * r ^ (m + 2)) := by
  have hr₁ : 0 < r₁ := by nlinarith
  let q : ℝ := r / r₁
  have hq : 0 < q := by
    dsimp [q]
    exact div_pos hr hr₁
  have hqhalf : q ≤ 1 / 2 := by
    dsimp [q]
    rw [div_le_iff₀ hr₁]
    nlinarith
  have hq1 : q < 1 := by linarith
  have hrLpos : 0 < rL := lt_of_lt_of_le hr hrL
  let M : ℝ := max 0 (Real.log rL)
  have hM : 0 ≤ M := by
    dsimp [M]
    exact le_max_left _ _
  have hΛbase : 12 + M ≤ Λ := by
    simpa [M] using hΛ
  have hΛ0 : 0 ≤ Λ := by linarith [hM, hΛbase]
  have hpoly := summable_shifted_rpow_mul_geometric hWD hq hq1
  have hscale_pow (m : ℕ) :
      (4 * ((m : ℝ) + 6) * Λ) ^ WD = (4 * Λ) ^ WD * ((m : ℝ) + 6) ^ WD := by
    rw [show 4 * ((m : ℝ) + 6) * Λ = (4 * Λ) * ((m : ℝ) + 6) by ring]
    exact Real.mul_rpow (by positivity) (by positivity)
  let C : ℝ := c₁ * r₁ * (4 * Λ) ^ WD * q ^ 2
  have hratio (m : ℕ) :
      (r₁ / r₁ ^ (m + 2)) * r ^ (m + 2) = r₁ * q ^ (m + 2) := by
    calc
      (r₁ / r₁ ^ (m + 2)) * r ^ (m + 2) =
          r₁ * (r ^ (m + 2) / r₁ ^ (m + 2)) := by
        field_simp [hr₁.ne']
      _ = r₁ * (r / r₁) ^ (m + 2) := by rw [← div_pow]
      _ = r₁ * q ^ (m + 2) := by rfl
  have hfirst_eq (m : ℕ) :
      c₁ * (r₁ / r₁ ^ (m + 2)) * (4 * ((m : ℝ) + 6) * Λ) ^ WD * r ^ (m + 2) =
        C * (((m : ℝ) + 6) ^ WD * q ^ m) := by
    rw [hscale_pow]
    calc
      _ = (c₁ * ((r₁ / r₁ ^ (m + 2)) * r ^ (m + 2))) *
          ((4 * Λ) ^ WD * ((m : ℝ) + 6) ^ WD) := by ring
      _ = (c₁ * (r₁ * q ^ (m + 2))) *
          ((4 * Λ) ^ WD * ((m : ℝ) + 6) ^ WD) := by rw [hratio]
      _ = C * (((m : ℝ) + 6) ^ WD * q ^ m) := by
        dsimp [C]
        rw [pow_add]
        ring
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hfirst : Summable (fun m : ℕ =>
      c₁ * (r₁ / r₁ ^ (m + 2)) * (4 * ((m : ℝ) + 6) * Λ) ^ WD * r ^ (m + 2)) := by
    refine Summable.of_nonneg_of_le (fun m => ?_) (fun m => le_of_eq (hfirst_eq m))
      (hpoly.mul_left C)
    rw [hfirst_eq m]
    exact mul_nonneg hC0 (by positivity)
  have hlog : Real.log r ≤ M := by
    calc
      Real.log r ≤ Real.log rL := Real.log_le_log hr hrL
      _ ≤ M := by dsimp [M]; exact le_max_right _ _
  have hexpbound (m : ℕ) :
      -5 * ((m : ℝ) + 6) * Λ + ((m : ℝ) + 2) * M ≤ -60 * (m : ℝ) := by
    have ht : 0 ≤ (m : ℝ) := by positivity
    have hx : 0 ≤ (m : ℝ) + 6 := by positivity
    have hmul : ((m : ℝ) + 6) * (12 + M) ≤ ((m : ℝ) + 6) * Λ :=
      mul_le_mul_of_nonneg_left hΛbase hx
    calc
      -5 * ((m : ℝ) + 6) * Λ + ((m : ℝ) + 2) * M ≤
          -5 * ((m : ℝ) + 6) * (12 + M) + ((m : ℝ) + 2) * M := by nlinarith
      _ = -60 * (m : ℝ) - 360 - (4 * (m : ℝ) + 28) * M := by ring
      _ ≤ -60 * (m : ℝ) := by
        nlinarith [mul_nonneg (show 0 ≤ 4 * (m : ℝ) + 28 by positivity) hM]
  have hrpow_bound (m : ℕ) :
      r ^ (m + 2) ≤ Real.exp (((m : ℝ) + 2) * M) := by
    calc
      r ^ (m + 2) = (Real.exp (Real.log r)) ^ (m + 2) := by rw [Real.exp_log hr]
      _ = Real.exp (((m + 2 : ℕ) : ℝ) * Real.log r) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (((m : ℝ) + 2) * M) := by
        apply Real.exp_le_exp.mpr
        have hmcast : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by norm_num
        rw [← hmcast]
        exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hexpgeom (m : ℕ) :
      Real.exp (-(5 / 4) * (4 * ((m : ℝ) + 6) * Λ)) *
          Real.exp (((m : ℝ) + 2) * M) ≤ (Real.exp (-60)) ^ m := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    convert hexpbound m using 1 <;> ring
  have hsecond_bound (m : ℕ) :
      c₂ * Real.exp (-(5 / 4) * (4 * ((m : ℝ) + 6) * Λ)) * r ^ (m + 2) ≤
        c₂ * (Real.exp (-60)) ^ m := by
    calc
      _ ≤ c₂ * Real.exp (-(5 / 4) * (4 * ((m : ℝ) + 6) * Λ)) *
          Real.exp (((m : ℝ) + 2) * M) :=
        mul_le_mul_of_nonneg_left (hrpow_bound m) (by positivity)
      _ = c₂ * (Real.exp (-(5 / 4) * (4 * ((m : ℝ) + 6) * Λ)) *
          Real.exp (((m : ℝ) + 2) * M)) := by ring
      _ ≤ c₂ * (Real.exp (-60)) ^ m :=
        mul_le_mul_of_nonneg_left (hexpgeom m) hc₂
  have hsecond : Summable (fun m : ℕ =>
      c₂ * Real.exp (-(5 / 4) * (4 * ((m : ℝ) + 6) * Λ)) * r ^ (m + 2)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) hsecond_bound ?_
    exact (summable_geometric_of_lt_one (Real.exp_nonneg (-60))
      (Real.exp_lt_one_iff.mpr (by norm_num : (-60 : ℝ) < 0))).mul_left c₂
  have hsum := hfirst.add hsecond
  convert hsum using 1
  funext m
  ring

end Hilbert16.AdditiveA
