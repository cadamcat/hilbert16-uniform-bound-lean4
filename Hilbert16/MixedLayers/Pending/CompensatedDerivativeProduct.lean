import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormAdd
import Hilbert16.MixedLayers.Pending.SnormCMul
import Hilbert16.MixedLayers.Pending.SnormMul
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

private theorem snorm_finset_sum_le {n : ℕ} (T : Set (Fin n → ℕ)) (w : ℝ≥0)
    {α : Type*} [DecidableEq α] (s : Finset α) (u : α → FastSeries n) :
    snorm T w (∑ i ∈ s, u i) ≤ ∑ i ∈ s, snorm T w (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [snorm]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (snorm_add_le T w _ _).trans (by
        simpa [add_comm] using add_le_add_right ih (snorm T w (u a)))

private theorem tsum_mul_tsum_nat_antidiagonal (a b : ℕ → ℝ≥0∞) :
    (∑' p, a p) * (∑' l, b l) =
      ∑' m, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
        a kl.1 * b kl.2 := by
  classical
  calc
    _ = ∑' p, a p * (∑' l, b l) := by rw [← ENNReal.tsum_mul_right]
    _ = ∑' p, ∑' l, a p * b l := by simp_rw [← ENNReal.tsum_mul_left]
    _ = ∑' kl : ℕ × ℕ, a kl.1 * b kl.2 := by
      simpa using
        (ENNReal.tsum_prod' (f := fun kl : ℕ × ℕ => a kl.1 * b kl.2)).symm
    _ = ∑' m, ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
          a kl.1 * b kl.2 := by
      rw [← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq
        (fun kl : ℕ × ℕ => a kl.1 * b kl.2)]
      change (∑' kl : Σ m : ℕ,
          ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m),
          a kl.2.val.1 * b kl.2.val.2) = _
      calc
        _ = ∑' m, ∑' kl :
            ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m),
            a kl.val.1 * b kl.val.2 := by
          simpa using (ENNReal.tsum_sigma
            (f := fun (m : ℕ)
              (kl : ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m)) =>
                a kl.val.1 * b kl.val.2))
        _ = _ := by
          apply tsum_congr
          intro m
          calc
            _ = ∑ kl :
                ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m),
                a kl.val.1 * b kl.val.2 := by
              exact tsum_fintype (β :=
                ↥(Finset.HasAntidiagonal.antidiagonal (A := ℕ) m))
                (L := .unconditional _)
                (fun kl => a kl.val.1 * b kl.val.2)
            _ = _ := by
              exact Finset.sum_finset_coe
                (fun kl : ℕ × ℕ => a kl.1 * b kl.2)
                (Finset.HasAntidiagonal.antidiagonal (A := ℕ) m)

/-- Source: `08-mixed.tex:825–850,1084–1118`.

Expand the state Cauchy product and derivative. For output degree m>=1, indices p+l=m+1 with l>=1 satisfy l/m<=2; absorb the derivative into the compensated inverse before summing. Use snorm_mul_le on the lower fast set, then ENNReal double-sum reindexing and the identity r^m=r^p*r^l/r. Drop the missing output degree0 and bound by the full product norms.
Constants: 2/r on the SAME positive state radius, with arbitrary ENNReal norms; no shrinking iteration disk. -/
theorem jnorm_compensated_derivative_product_le {n : ℕ}
    {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w r : ℝ≥0) (hr : 0 < r)
    (g f : StateSeries n) :
    jnorm T w r (stateCompensatedPrimitive (g * PowerSeries.derivative f)) ≤
      2 * (r : ℝ≥0∞)⁻¹ * jnorm T w r g * jnorm T w r f := by
  classical
  let R : ℝ≥0∞ := (r : ℝ≥0∞)
  let a : ℕ → ℝ≥0∞ := fun p =>
    snorm T w (PowerSeries.coeff p g) * R ^ p
  let b : ℕ → ℝ≥0∞ := fun l =>
    snorm T w (PowerSeries.coeff (l + 1) f) * R ^ (l + 1)
  let c : ℕ → ℝ≥0∞ := fun m =>
    snorm T w (PowerSeries.coeff m
      (stateCompensatedPrimitive (g * PowerSeries.derivative f))) * R ^ m
  let K : ℝ≥0∞ := 2 * R⁻¹
  have hRpos : 0 < R := by
    dsimp [R]
    exact_mod_cast hr
  have hRne : R ≠ 0 := ne_of_gt hRpos
  have hRtop : R ≠ ∞ := by
    dsimp [R]
    exact ENNReal.coe_ne_top
  have hpow {m p l : ℕ} (hpl : p + l = m) :
      R ^ m = R⁻¹ * (R ^ p * R ^ (l + 1)) := by
    rw [← hpl, pow_add, pow_succ]
    calc
      R ^ p * R ^ l = 1 * (R ^ p * R ^ l) := by simp
      _ = (R⁻¹ * R) * (R ^ p * R ^ l) := by
        rw [← ENNReal.inv_mul_cancel hRne hRtop]
      _ = R⁻¹ * (R ^ p * (R ^ l * R)) := by ac_rfl
  have hrow (m : ℕ) :
      c m ≤ K * ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
        a kl.1 * b kl.2 := by
    by_cases hm : m = 0
    · simp [c, stateCompensatedPrimitive, hm, snorm]
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    have hsource : PowerSeries.coeff m (g * PowerSeries.derivative f) =
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
          PowerSeries.coeff kl.1 g * PowerSeries.coeff kl.2 (PowerSeries.derivative f) :=
      PowerSeries.coeff_mul m g (PowerSeries.derivative f)
    have hprimitive : PowerSeries.coeff m
        (stateCompensatedPrimitive (g * PowerSeries.derivative f)) =
          MvPowerSeries.C (1 / (m : ℂ)) * PowerSeries.coeff m
            (g * PowerSeries.derivative f) := by
      simp [stateCompensatedPrimitive, hm]
    have hmn : (0 : ℝ≥0) < (m : ℝ≥0) := by exact_mod_cast hmpos
    have hfactor {l : ℕ} (hlm : l ≤ m) :
        (‖1 / (m : ℂ)‖₊ : ℝ≥0∞) * (l + 1 : ℝ≥0∞) ≤ 2 := by
      have hnumNat : l + 1 ≤ 2 * m := by omega
      have hnum : (l + 1 : ℝ≥0) ≤ 2 * (m : ℝ≥0) := by exact_mod_cast hnumNat
      have hratioNN : ‖1 / (m : ℂ)‖₊ * (l + 1 : ℝ≥0) ≤ 2 := by
        rw [nnnorm_div, Complex.nnnorm_natCast]
        simp only [nnnorm_one]
        simp only [one_div]
        change (m : ℝ≥0)⁻¹ * (l + 1 : ℝ≥0) ≤ 2
        calc
          (m : ℝ≥0)⁻¹ * (l + 1 : ℝ≥0) = (l + 1 : ℝ≥0) / (m : ℝ≥0) := by
            rw [div_eq_mul_inv]
            ac_rfl
          _ ≤ 2 := (div_le_iff₀ hmn).2 hnum
      exact_mod_cast hratioNN
    have hrow' : c m ≤ K *
        ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
          a kl.1 * b kl.2 := by
      change snorm T w (PowerSeries.coeff m
        (stateCompensatedPrimitive (g * PowerSeries.derivative f))) * R ^ m ≤ _
      rw [hprimitive, snorm_C_mul, hsource]
      calc
        _ ≤ (‖1 / (m : ℂ)‖₊ : ℝ≥0∞) *
              (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
                snorm T w (PowerSeries.coeff kl.1 g *
                  PowerSeries.coeff kl.2 (PowerSeries.derivative f))) * R ^ m := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (snorm_finset_sum_le (T := T) (w := w)
                (s := Finset.HasAntidiagonal.antidiagonal (A := ℕ) m)
                (u := fun kl : ℕ × ℕ => PowerSeries.coeff kl.1 g *
                  PowerSeries.coeff kl.2 (PowerSeries.derivative f))) (by positivity))
            (by positivity)
        _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
              ((‖1 / (m : ℂ)‖₊ : ℝ≥0∞) *
                snorm T w (PowerSeries.coeff kl.1 g *
                  PowerSeries.coeff kl.2 (PowerSeries.derivative f)) * R ^ m) := by
          calc
            _ = (‖1 / (m : ℂ)‖₊ : ℝ≥0∞) *
                ((∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
                  snorm T w (PowerSeries.coeff kl.1 g *
                    PowerSeries.coeff kl.2 (PowerSeries.derivative f))) * R ^ m) := by
                  ac_rfl
            _ = (‖1 / (m : ℂ)‖₊ : ℝ≥0∞) *
                ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
                  (snorm T w (PowerSeries.coeff kl.1 g *
                    PowerSeries.coeff kl.2 (PowerSeries.derivative f)) * R ^ m) := by
                  congr 1
                  rw [Finset.sum_mul]
            _ = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
                ((‖1 / (m : ℂ)‖₊ : ℝ≥0∞) *
                  (snorm T w (PowerSeries.coeff kl.1 g *
                    PowerSeries.coeff kl.2 (PowerSeries.derivative f)) * R ^ m)) := by
                  rw [Finset.mul_sum]
            _ = _ := by
              apply Finset.sum_congr rfl
              intro kl hkl
              ac_rfl
        _ ≤ ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
              (K * (a kl.1 * b kl.2)) := by
          apply Finset.sum_le_sum
          intro kl hkl
          have hkl' : kl.1 + kl.2 = m :=
            Finset.HasAntidiagonal.mem_antidiagonal.mp hkl
          have hlm : kl.2 ≤ m := by omega
          have hderiv : PowerSeries.coeff kl.2 (PowerSeries.derivative f) =
              MvPowerSeries.C ((kl.2 + 1 : ℕ) : ℂ) *
                PowerSeries.coeff (kl.2 + 1) f := by
            rw [PowerSeries.coeff_derivative]
            have hcast : ((kl.2 + 1 : ℕ) : FastSeries n) =
                MvPowerSeries.C ((kl.2 + 1 : ℕ) : ℂ) := by
              rw [← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ℂ))]
            calc
              _ = PowerSeries.coeff (kl.2 + 1) f *
                    ((kl.2 + 1 : ℕ) : FastSeries n) := by
                congr 1
                norm_cast
              _ = _ := by rw [hcast]; ac_rfl
          have htermSeries :
              PowerSeries.coeff kl.1 g * PowerSeries.coeff kl.2
                  (PowerSeries.derivative f) =
                MvPowerSeries.C ((kl.2 + 1 : ℕ) : ℂ) *
                  (PowerSeries.coeff kl.1 g * PowerSeries.coeff (kl.2 + 1) f) := by
            rw [hderiv]
            ac_rfl
          have htermNorm :
              snorm T w (PowerSeries.coeff kl.1 g * PowerSeries.coeff kl.2
                  (PowerSeries.derivative f)) ≤
                (kl.2 + 1 : ℝ≥0∞) *
                  snorm T w (PowerSeries.coeff kl.1 g) *
                    snorm T w (PowerSeries.coeff (kl.2 + 1) f) := by
            rw [htermSeries, snorm_C_mul]
            have hmul := snorm_mul_le hT w
              (PowerSeries.coeff kl.1 g) (PowerSeries.coeff (kl.2 + 1) f)
            calc
              _ = (kl.2 + 1 : ℝ≥0∞) *
                    snorm T w (PowerSeries.coeff kl.1 g *
                      PowerSeries.coeff (kl.2 + 1) f) := by
                simp only [Complex.nnnorm_natCast]
                norm_cast
              _ ≤ (kl.2 + 1 : ℝ≥0∞) *
                    (snorm T w (PowerSeries.coeff kl.1 g) *
                      snorm T w (PowerSeries.coeff (kl.2 + 1) f)) :=
                mul_le_mul_of_nonneg_left hmul (by positivity)
              _ = _ := by ac_rfl
          have hfactor' := hfactor hlm
          calc
            _ ≤ (‖1 / (m : ℂ)‖₊ : ℝ≥0∞) *
                ((kl.2 + 1 : ℝ≥0∞) *
                  snorm T w (PowerSeries.coeff kl.1 g) *
                    snorm T w (PowerSeries.coeff (kl.2 + 1) f)) * R ^ m :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left htermNorm (by positivity)) (by positivity)
            _ ≤ 2 * (snorm T w (PowerSeries.coeff kl.1 g) *
                  snorm T w (PowerSeries.coeff (kl.2 + 1) f)) * R ^ m := by
              have hcoef :
                  (‖1 / (m : ℂ)‖₊ : ℝ≥0∞) * (kl.2 + 1 : ℝ≥0∞) ≤ 2 := hfactor hlm
              calc
                _ = ((‖1 / (m : ℂ)‖₊ : ℝ≥0∞) *
                    (kl.2 + 1 : ℝ≥0∞)) *
                    (snorm T w (PowerSeries.coeff kl.1 g) *
                      snorm T w (PowerSeries.coeff (kl.2 + 1) f)) * R ^ m := by
                    ac_rfl
                _ ≤ 2 * (snorm T w (PowerSeries.coeff kl.1 g) *
                      snorm T w (PowerSeries.coeff (kl.2 + 1) f)) * R ^ m := by
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hcoef (by positivity)) (by positivity)
            _ = K * (a kl.1 * b kl.2) := by
              rw [hpow hkl']
              simp [K, a, b]
              ac_rfl
        _ = K * ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
              a kl.1 * b kl.2 := by rw [Finset.mul_sum]
    exact hrow'
  have hsum : (∑' m, c m) ≤
      K * ((∑' p, a p) * (∑' l, b l)) := by
    calc
      _ ≤ ∑' m, K *
          ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
            a kl.1 * b kl.2 := ENNReal.tsum_le_tsum hrow
      _ = K * ∑' m,
          ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal (A := ℕ) m,
            a kl.1 * b kl.2 := by rw [ENNReal.tsum_mul_left]
      _ = K * ((∑' p, a p) * (∑' l, b l)) := by
        rw [← tsum_mul_tsum_nat_antidiagonal]
      _ = _ := by ac_rfl
  have hb : (∑' l, b l) ≤ jnorm T w r f := by
    change (∑' l, snorm T w (PowerSeries.coeff (l + 1) f) * R ^ (l + 1)) ≤
      ∑' q, snorm T w (PowerSeries.coeff q f) * R ^ q
    exact ENNReal.tsum_comp_le_tsum_of_injective
      (f := Nat.succ) (fun x y hxy => Nat.succ.inj hxy)
      (fun q : ℕ => snorm T w (PowerSeries.coeff q f) * R ^ q)
  change (∑' m, c m) ≤ 2 * R⁻¹ * jnorm T w r g * jnorm T w r f
  calc
    _ ≤ K * (jnorm T w r g * jnorm T w r f) := by
      calc
        _ ≤ K * ((∑' p, a p) * (∑' l, b l)) := by
          exact hsum
        _ ≤ K * (jnorm T w r g * jnorm T w r f) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [show (∑' p, a p) = jnorm T w r g by simp [a, jnorm, R]]
          exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by simp [K, R]; ac_rfl

end Hilbert16.MixedLayers
