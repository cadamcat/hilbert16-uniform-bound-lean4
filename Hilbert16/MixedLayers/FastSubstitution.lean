import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastJointSeries
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.TaylorProduct
import Hilbert16.MixedLayers.Pending.VcompAdd
import Hilbert16.MixedLayers.Pending.VcompC
import Hilbert16.MixedLayers.Pending.VcompChain
import Hilbert16.MixedLayers.Pending.VcompMul
import Hilbert16.MixedLayers.Pending.VcompX
/-!
# Substituting the balanced detuning for the external scalar

A coefficient family depending analytically on the external scalar `z` has a
Taylor series in `z` with fast-series coefficients; substituting a fast series
`β` without constant term for `z` is a ring homomorphism. When `β` is balanced
(`Δ β = 0`) the substitution commutes with the layer derivation. Polynomial
expressions in analytic families are substituted termwise.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {n : ℕ}

theorem ser_cf (s : FastSeries n) : ser (fun κ => cf s κ) = s :=
  ser_ext fun κ => cf_ser _ _

/-- A family independent of the scalar has a constant Taylor series. -/
theorem taylorSeries_const (a : (Fin n → ℕ) → ℂ) :
    taylorSeries (fun κ (_ : ℂ) => a κ) = PowerSeries.C (ser a) := by
  ext j : 1
  apply ser_ext
  intro κ
  rw [cf_coeff_taylorSeries, iteratedDeriv_const, PowerSeries.coeff_C]
  by_cases hj : j = 0
  · subst hj
    simp [cf_ser]
  · simp [hj, cf]

theorem taylorSeries_add {A B : (Fin n → ℕ) → ℂ → ℂ} (hA : ∀ κ, AnalyticAt ℂ (A κ) 0)
    (hB : ∀ κ, AnalyticAt ℂ (B κ) 0) :
    taylorSeries (fun κ z => A κ z + B κ z) = taylorSeries A + taylorSeries B := by
  ext j : 1
  apply ser_ext
  intro κ
  rw [map_add, cf_add', cf_coeff_taylorSeries, cf_coeff_taylorSeries, cf_coeff_taylorSeries,
    iteratedDeriv_fun_add (hA κ).contDiffAt (hB κ).contDiffAt, add_div]

theorem taylorSeries_sub {A B : (Fin n → ℕ) → ℂ → ℂ} (hA : ∀ κ, AnalyticAt ℂ (A κ) 0)
    (hB : ∀ κ, AnalyticAt ℂ (B κ) 0) :
    taylorSeries (fun κ z => A κ z - B κ z) = taylorSeries A - taylorSeries B := by
  ext j : 1
  apply ser_ext
  intro κ
  rw [map_sub, cf_sub', cf_coeff_taylorSeries, cf_coeff_taylorSeries, cf_coeff_taylorSeries,
    iteratedDeriv_fun_sub (hA κ).contDiffAt (hB κ).contDiffAt, sub_div]

/-- Taylor coefficients at zero of `(d + b z) f(z)`. -/
theorem iteratedDeriv_affine_mul {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (d b : ℂ) (j : ℕ) :
    iteratedDeriv j (fun z => (d + b * z) * f z) 0 =
      d * iteratedDeriv j f 0 + b * ((j : ℂ) * if j = 0 then 0 else iteratedDeriv (j - 1) f 0) := by
  have e : (fun z => (d + b * z) * f z) = fun z => d * f z + b * (z * f z) := by
    funext z
    ring
  have hzf : ContDiffAt ℂ (j : WithTop ℕ∞) (fun z => z * f z) 0 :=
    contDiffAt_id.mul hf.contDiffAt
  rw [e, iteratedDeriv_fun_add (contDiffAt_const.mul hf.contDiffAt) (contDiffAt_const.mul hzf),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hm := iteratedDeriv_fun_mul (f := id) (g := f) (x := 0) (n := j) contDiffAt_id
    hf.contDiffAt
  simp only [id] at hm
  rw [hm]
  congr 2
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp
  · rw [if_neg hj.ne', Finset.sum_eq_single 1]
    · simp [iteratedDeriv_fun_id_zero]
    · intro i _ hi
      simp [iteratedDeriv_id, hi]
    · intro h1
      exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- The Taylor series of `(w κ + a + b z) A κ z`. -/
theorem taylorSeries_affine_mul {A : (Fin n → ℕ) → ℂ → ℂ} (hA : ∀ κ, AnalyticAt ℂ (A κ) 0)
    (w : (Fin n → ℕ) → ℂ) (a b : ℂ) :
    taylorSeries (fun κ z => (w κ + a + b * z) * A κ z) =
      vwderiv w (taylorSeries A) + PowerSeries.C (MvPowerSeries.C a) * taylorSeries A +
        PowerSeries.C (MvPowerSeries.C b) * PowerSeries.X * taylorSeries A := by
  ext j : 1
  apply ser_ext
  intro κ
  rw [map_add, map_add, cf_add', cf_add', cf_coeff_taylorSeries, iteratedDeriv_affine_mul (hA κ)]
  simp only [vwderiv, PowerSeries.coeff_mk, cf_wderiv, cf_coeff_taylorSeries,
    PowerSeries.coeff_C_mul, cf_C_mul, mul_assoc, PowerSeries.coeff_C_mul_X_pow]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp [PowerSeries.coeff_zero_X_mul, cf]
    ring
  · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [PowerSeries.coeff_succ_X_mul, cf_coeff_taylorSeries, if_neg (by omega),
      Nat.add_sub_cancel, Nat.factorial_succ]
    have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    push_cast
    field_simp

/-- Substituting a balanced series commutes with the layer derivation. -/
theorem wderiv_vcomp_balanced {w : (Fin n → ℕ) → ℂ} (hw : IsAddWeight w) {β : FastSeries n}
    (hβ : MvPowerSeries.constantCoeff β = 0) (hbal : wderiv w β = 0) (f : StateSeries n) :
    wderiv w (vcomp f β) = vcomp (vwderiv w f) β := by
  rw [wderiv_vcomp hw hβ, hbal, mul_zero, add_zero]

/-- Substitution of products. -/
theorem vcomp_taylorSeries_product {A B : (Fin n → ℕ) → ℂ → ℂ}
    (hA : ∀ κ, AnalyticAt ℂ (A κ) 0) (hB : ∀ κ, AnalyticAt ℂ (B κ) 0) {β : FastSeries n}
    (hβ : MvPowerSeries.constantCoeff β = 0) :
    vcomp (taylorSeries fun κ z => mixedCoefficientProduct (fun ν => A ν z) (fun ν => B ν z) κ) β =
      vcomp (taylorSeries A) β * vcomp (taylorSeries B) β := by
  rw [taylorSeries_product hA hB, vcomp_mul hβ]

/-- Polynomial expressions in families analytic in the scalar are analytic, and
substituting the scalar commutes with evaluating the polynomial. -/
theorem vcomp_taylorSeries_eval {ι : Type*} (Q : MvPolynomial ι (FastSeries n))
    {t : ι → (Fin n → ℕ) → ℂ → ℂ} (ht : ∀ l κ, AnalyticAt ℂ (t l κ) 0) {β : FastSeries n}
    (hβ : MvPowerSeries.constantCoeff β = 0) :
    (∀ κ, AnalyticAt ℂ (fun z => cf (MvPolynomial.eval (fun l => ser fun κ' => t l κ' z) Q) κ) 0) ∧
      vcomp (taylorSeries fun κ z => cf (MvPolynomial.eval (fun l => ser fun κ' => t l κ' z) Q) κ) β =
        MvPolynomial.eval (fun l => vcomp (taylorSeries (t l)) β) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C]
    refine ⟨fun κ => analyticAt_const, ?_⟩
    rw [taylorSeries_const (fun κ => cf a κ), vcomp_C, ser_cf]
  | add p q hp hq =>
    simp only [map_add, cf_add']
    refine ⟨fun κ => (hp.1 κ).add (hq.1 κ), ?_⟩
    rw [taylorSeries_add hp.1 hq.1, vcomp_add, hp.2, hq.2]
  | mul_X p l hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    have hprod : ∀ z κ, cf (MvPolynomial.eval (fun l => ser fun κ' => t l κ' z) p *
        ser (fun κ' => t l κ' z)) κ =
        mixedCoefficientProduct
          (fun ν => cf (MvPolynomial.eval (fun l => ser fun κ' => t l κ' z) p) ν)
          (fun ν => t l ν z) κ := by
      intro z κ
      rw [mixedCoefficientProduct_eq_cf, ser_cf]
    simp only [hprod]
    refine ⟨fun κ => ?_, ?_⟩
    · have := analyticOnNhd_mixedCoefficientProduct (U := ({0} : Set ℂ)) (μ := κ)
        (a := fun ν z => cf (MvPolynomial.eval (fun l => ser fun κ' => t l κ' z) p) ν)
        (b := fun ν z => t l ν z) (fun ν _ z hz => by rw [hz]; exact hp.1 ν)
        (fun ν _ z hz => by rw [hz]; exact ht l ν)
      exact this 0 rfl
    · rw [vcomp_taylorSeries_product hp.1 (ht l) hβ, hp.2]

end Hilbert16.MixedLayers
