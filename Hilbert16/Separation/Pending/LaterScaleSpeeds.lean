import Hilbert16.Blueprint.FlagGeometry
/-!
Beyond a large logarithmic gap the later scales and their speeds are
negligible against the leading scale and speed of the band.
Source: 02-flags.tex:510–553, 636–697; 03-separation.tex:413–433.
-/

open Set Filter Hilbert16.Blueprint

namespace Hilbert16.Separation

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/- Proof sketch. For `p < r`: `‖scale r z‖ = exp (Re L_r z) ≤ exp (f_r + 1/16)` and
`‖scale p z‖ ≥ exp (f_p - 1/16)` by `geometry.angular_real` (j = p ≤ r) and
`herror`, with `f_i := P.referenceLog i z.re`; `P.rate r z.re < P.rate p z.re` by
`geometry.real_rate_order` (start from `hz.1`); so each summand has norm at most
`2 * rate p * exp (1/8) * exp (-G0) * ‖scale p z‖`, and `exp (-G0) ≤ 1 / (1 + G0)`
(`Real.add_one_le_exp`). There are at most `m` summands, and
`W * m * 2 * exp (1/8) / (1 + 64 (W + 1) (m + 1)) ≤ 1/24`. -/
/-- Later scales times speeds are at most a twenty-fourth of the leading
scale times speed, after a large logarithmic gap.
Source: 02-flags.tex:510–553, 636–697; 03-separation.tex:413–433. -/
theorem later_scale_speed_sum_le (geometry : AngularGeometry P) {sign : Bool} {p : Fin m}
    {z : ℂ} (hz : z ∈ (geometry.room sign p).domain)
    (herror : geometry.error.value z.re ≤ 1 / 16) {W G0 : ℝ} (hW : 0 ≤ W)
    (hG0 : 64 * (W + 1) * (m + 1) ≤ G0)
    (hgap : ∀ r, p < r → G0 ≤ P.referenceLog p z.re - P.referenceLog r z.re)
    (D : Fin m → ℂ) (hD : ∀ r, p < r → ‖D r‖ ≤ 2 * P.rate r z.re) :
    W * ‖∑ r ∈ Finset.univ.filter (p < ·), (geometry.determination sign p).scale r z * D r‖ ≤
      P.rate p z.re * ‖(geometry.determination sign p).scale p z‖ / 24 := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter (p < ·)
  let K : ℝ := 2 * Real.exp (-G0) * Real.exp (1 / 8)
  change W * ‖∑ r ∈ S, (geometry.determination sign p).scale r z * D r‖ ≤
    P.rate p z.re * ‖(geometry.determination sign p).scale p z‖ / 24
  have hstart : (geometry.room sign p).start < z.re := hz.1
  have hpRate : 0 < P.rate p z.re := geometry.rates_positive sign p z.re hstart
  have hreal (r : Fin m) (hpr : p < r) :
      |((geometry.determination sign p).logarithm r z).re - P.referenceLog r z.re| ≤
        geometry.error.value z.re :=
    geometry.angular_real sign p r z (le_of_lt hpr) hz
  have hrealP :
      |((geometry.determination sign p).logarithm p z).re - P.referenceLog p z.re| ≤
        geometry.error.value z.re :=
    geometry.angular_real sign p p z le_rfl hz
  have hscaleP : Real.exp (P.referenceLog p z.re - 1 / 16) ≤
      ‖(geometry.determination sign p).scale p z‖ := by
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hlow := (abs_le.mp hrealP).1
    linarith
  have hscaleR (r : Fin m) (hpr : p < r) :
      ‖(geometry.determination sign p).scale r z‖ ≤
        Real.exp (P.referenceLog p z.re - G0 + 1 / 16) := by
    rw [BandDetermination.scale, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hupper := (abs_le.mp (hreal r hpr)).2
    have hgapr := hgap r hpr
    linarith [herror]
  have hterm (r : Fin m) (hpr : p < r) :
      ‖(geometry.determination sign p).scale r z * D r‖ ≤
        (P.rate p z.re * K) * ‖(geometry.determination sign p).scale p z‖ := by
    have hrateOrder : P.rate r z.re ≤ P.rate p z.re :=
      (geometry.real_rate_order sign p p r z.re hstart hpr).le
    have hDsmall : ‖D r‖ ≤ 2 * P.rate p z.re :=
      (hD r hpr).trans (mul_le_mul_of_nonneg_left hrateOrder (by norm_num))
    have hexpeq : Real.exp (P.referenceLog p z.re - G0 + 1 / 16) =
        Real.exp (-G0) * Real.exp (1 / 8) *
          Real.exp (P.referenceLog p z.re - 1 / 16) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    calc
      ‖(geometry.determination sign p).scale r z * D r‖ =
          ‖(geometry.determination sign p).scale r z‖ * ‖D r‖ := norm_mul _ _
      _ ≤ ‖(geometry.determination sign p).scale r z‖ * (2 * P.rate p z.re) :=
          mul_le_mul_of_nonneg_left hDsmall (norm_nonneg _)
      _ ≤ Real.exp (P.referenceLog p z.re - G0 + 1 / 16) *
            (2 * P.rate p z.re) :=
          mul_le_mul_of_nonneg_right (hscaleR r hpr) (by positivity)
      _ = (P.rate p z.re * K) *
            Real.exp (P.referenceLog p z.re - 1 / 16) := by
          rw [hexpeq]
          dsimp [K]
          ring
      _ ≤ (P.rate p z.re * K) *
            ‖(geometry.determination sign p).scale p z‖ :=
          mul_le_mul_of_nonneg_left hscaleP (by positivity)
  let B : ℝ := (P.rate p z.re * K) * ‖(geometry.determination sign p).scale p z‖
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    positivity
  have hsum : ∑ r ∈ S, ‖(geometry.determination sign p).scale r z * D r‖ ≤
      (S.card : ℝ) * B := by
    calc
      ∑ r ∈ S, ‖(geometry.determination sign p).scale r z * D r‖ ≤
          ∑ r ∈ S, B :=
            Finset.sum_le_sum fun r hr => by
              have hpr : p < r := (Finset.mem_filter.mp hr).2
              exact hterm r hpr
      _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
  have hcardNat : S.card ≤ m := by
    simpa only [Fintype.card_fin] using (Finset.card_le_univ S)
  have hcard : (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcardNat
  have hsumBound : ∑ r ∈ S, ‖(geometry.determination sign p).scale r z * D r‖ ≤
      (m : ℝ) * B := by
    exact hsum.trans (mul_le_mul_of_nonneg_right hcard hB_nonneg)
  have hnormBound : ‖∑ r ∈ S, (geometry.determination sign p).scale r z * D r‖ ≤
      (m : ℝ) * B := (norm_sum_le _ _).trans hsumBound
  let B0 : ℝ := 64 * (W + 1) * ((m : ℝ) + 1)
  have hB0le : B0 ≤ 1 + G0 := by
    dsimp [B0]
    linarith [hG0]
  have hB0pos : 0 < B0 := by
    dsimp [B0]
    positivity
  have hdecay : Real.exp (-G0) ≤ B0⁻¹ := by
    calc
      Real.exp (-G0) = (Real.exp G0)⁻¹ := by rw [Real.exp_neg]
      _ ≤ (1 + G0)⁻¹ :=
        by
          simpa [one_div, add_comm] using
            (one_div_le_one_div_of_le (by linarith [hB0pos, hB0le])
              (Real.add_one_le_exp G0))
      _ ≤ B0⁻¹ := by
        simpa [one_div] using (one_div_le_one_div_of_le hB0pos hB0le)
  have hExpLower : (7 : ℝ) / 8 ≤ (Real.exp (1 / 8))⁻¹ := by
    have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
    rw [Real.exp_neg] at h
    norm_num at h
    exact h
  have hExpUpper : Real.exp (1 / 8) ≤ 4 / 3 := by
    have hinv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 7 / 8) hExpLower
    calc
      Real.exp (1 / 8) = ((Real.exp (1 / 8))⁻¹)⁻¹ := by simp
      _ ≤ ((7 : ℝ) / 8)⁻¹ := by simpa [one_div] using hinv
      _ = 8 / 7 := by norm_num
      _ ≤ 4 / 3 := by norm_num
  have hdenPos : 0 < (W + 1) * ((m : ℝ) + 1) := by positivity
  have hratioNumerator : W * (m : ℝ) ≤ (W + 1) * ((m : ℝ) + 1) := by
    exact mul_le_mul (by linarith) (by linarith) (Nat.cast_nonneg m) (by positivity)
  have hratio : W * (m : ℝ) / ((W + 1) * ((m : ℝ) + 1)) ≤ 1 := by
    rw [div_le_iff₀ hdenPos]
    simpa using hratioNumerator
  have hsmall : W * (m : ℝ) * K ≤ 1 / 24 := by
    dsimp [K]
    calc
      W * (m : ℝ) * (2 * Real.exp (-G0) * Real.exp (1 / 8)) ≤
          W * (m : ℝ) * (2 * (B0⁻¹ * (4 / 3))) := by
            have hfactor : Real.exp (-G0) * Real.exp (1 / 8) ≤ B0⁻¹ * (4 / 3) :=
              mul_le_mul hdecay hExpUpper (Real.exp_nonneg _)
                (inv_nonneg.mpr hB0pos.le)
            calc
              W * (m : ℝ) * (2 * Real.exp (-G0) * Real.exp (1 / 8)) =
                  W * (m : ℝ) * (2 * (Real.exp (-G0) * Real.exp (1 / 8))) := by ring
              _ ≤ W * (m : ℝ) * (2 * (B0⁻¹ * (4 / 3))) := by
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hfactor (by norm_num))
                  (mul_nonneg hW (Nat.cast_nonneg m))
      _ = (1 / 24) *
          (W * (m : ℝ) / ((W + 1) * ((m : ℝ) + 1))) := by
            dsimp [B0]
            field_simp [ne_of_gt hdenPos]
            ring
      _ ≤ 1 / 24 := by
            calc
              (1 / 24) * (W * (m : ℝ) / ((W + 1) * ((m : ℝ) + 1))) ≤
                  (1 / 24) * 1 :=
                mul_le_mul_of_nonneg_left hratio (by norm_num : (0 : ℝ) ≤ 1 / 24)
              _ = 1 / 24 := by ring
  calc
    W * ‖∑ r ∈ S, (geometry.determination sign p).scale r z * D r‖ ≤
        W * ((m : ℝ) * B) := mul_le_mul_of_nonneg_left hnormBound hW
    _ = (W * (m : ℝ) * K) *
          (P.rate p z.re * ‖(geometry.determination sign p).scale p z‖) := by
        dsimp [B, K]
        ring
    _ ≤ (1 / 24) *
          (P.rate p z.re * ‖(geometry.determination sign p).scale p z‖) :=
        mul_le_mul_of_nonneg_right hsmall (mul_nonneg hpRate.le (norm_nonneg _))
    _ = P.rate p z.re * ‖(geometry.determination sign p).scale p z‖ / 24 := by ring

end Hilbert16.Separation
