import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompTrunc
import Hilbert16.MixedLayers.Pending.WderivMul
/-!
# Chain rule for state substitution
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem fastDegree_eq_finsuppDegree {n : ℕ} (d : Fin n →₀ ℕ) :
    additiveFastDegree (⇑d) = Finsupp.degree d := by
  simp [additiveFastDegree, Finsupp.degree_eq_sum]

private theorem addWeight_zero {n : ℕ} {w : (Fin n → ℕ) → ℂ} (hw : IsAddWeight w) :
    w 0 = 0 := by
  have h := hw (0 : Fin n → ℕ) 0
  have h' : w 0 + 0 = w 0 + w 0 := by simpa using h
  exact (add_left_cancel h').symm

private theorem wderiv_one_local {n : ℕ} {w : (Fin n → ℕ) → ℂ}
    (hw : IsAddWeight w) : wderiv w (1 : FastSeries n) = 0 := by
  have h0 := addWeight_zero hw
  funext d
  change w (⇑d) * MvPowerSeries.coeff d (1 : FastSeries n) = 0
  by_cases hd : d = 0
  · subst d
    simp [h0]
  · rw [MvPowerSeries.coeff_one]
    simp [hd]

private theorem wderiv_mul_local {n : ℕ} {w : (Fin n → ℕ) → ℂ}
    (hw : IsAddWeight w) (s t : FastSeries n) :
    wderiv w (s * t) = wderiv w s * t + s * wderiv w t := by
  classical
  funext d
  change w (⇑d) * MvPowerSeries.coeff d (s * t) =
    MvPowerSeries.coeff d (wderiv w s * t + s * wderiv w t)
  rw [MvPowerSeries.coeff_mul, map_add, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  simp only [wderiv, MvPowerSeries.coeff_apply]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have hpd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hweight : w (⇑d) = w (⇑p.1) + w (⇑p.2) := by
    rw [← hpd]
    change w (⇑p.1 + ⇑p.2) = _
    exact hw _ _
  rw [hweight]
  ring

private theorem coeff_zero_of_degree_lt_pow {n : ℕ} {φ a : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) {d : Fin n →₀ ℕ} {m : ℕ}
    (hd : Finsupp.degree d < m) :
    MvPowerSeries.coeff d (a * φ ^ m) = 0 := by
  have hpow : (m : ℕ∞) ≤ (φ ^ m).order :=
    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero m hφ
  have hmul : (m : ℕ∞) ≤ (a * φ ^ m).order := by
    calc
      (m : ℕ∞) ≤ (m : ℕ∞) + a.order := by simp
      _ = a.order + (m : ℕ∞) := by ac_rfl
      _ ≤ a.order + (φ ^ m).order := add_le_add_right hpow a.order
      _ ≤ (a * φ ^ m).order := MvPowerSeries.order_mul_ge
  have hdeg : ((Finsupp.degree (R := ℕ) d : ℕ) : ℕ∞) < (m : ℕ∞) := by
    exact_mod_cast hd
  exact MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hdeg hmul)

private theorem coeff_vcomp_finite_bound {n : ℕ} {f : StateSeries n} {φ : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) {d : Fin n →₀ ℕ} {D : ℕ}
    (hD : additiveFastDegree (⇑d) ≤ D) :
    MvPowerSeries.coeff d (vcomp f φ) =
      ∑ m ∈ Finset.range (D + 1),
        MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) := by
  classical
  rw [MvPowerSeries.coeff_apply, vcomp]
  apply Finset.sum_subset
  · intro m hm
    simp only [Finset.mem_range] at hm ⊢
    omega
  · intro m hmD hmN
    have hN : additiveFastDegree (⇑d) + 1 ≤ m := by
      have hm' : ¬ m < additiveFastDegree (⇑d) + 1 := by
        simpa only [Finset.mem_range] using hmN
      omega
    have hdeg : Finsupp.degree d < m := by
      rw [← fastDegree_eq_finsuppDegree]
      omega
    exact coeff_zero_of_degree_lt_pow hφ hdeg

private theorem wderiv_pow_succ_local {n : ℕ} {w : (Fin n → ℕ) → ℂ}
    (hw : IsAddWeight w) (φ : FastSeries n) (m : ℕ) :
    wderiv w (φ ^ (m + 1)) =
      ((m + 1 : ℕ) : FastSeries n) * φ ^ m * wderiv w φ := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        wderiv w (φ ^ (Nat.succ m + 1)) =
            wderiv w (φ ^ Nat.succ m * φ) := by rw [pow_succ]
        _ = wderiv w (φ ^ Nat.succ m) * φ + φ ^ Nat.succ m * wderiv w φ :=
          wderiv_mul_local hw _ _
        _ = (((m + 1 : ℕ) : FastSeries n) * φ ^ m * wderiv w φ) * φ +
              φ ^ Nat.succ m * wderiv w φ := by rw [ih]
        _ = ((Nat.succ m + 1 : ℕ) : FastSeries n) * φ ^ Nat.succ m *
              wderiv w φ := by
          rw [pow_succ]
          simp only [Nat.cast_succ]
          ring

private theorem coeff_power_mul_wderiv_zero {n : ℕ} {w : (Fin n → ℕ) → ℂ}
    (hw : IsAddWeight w) {φ a : FastSeries n} (hφ : MvPowerSeries.constantCoeff φ = 0)
    {d : Fin n →₀ ℕ} {N : ℕ} (hd : Finsupp.degree d ≤ N) :
    MvPowerSeries.coeff d (a * φ ^ N * wderiv w φ) = 0 := by
  have hw0 := addWeight_zero hw
  have hconst : MvPowerSeries.constantCoeff (wderiv w φ) = 0 := by
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
    change w 0 * MvPowerSeries.coeff 0 φ = 0
    simp [hw0]
  have hpow : (N : ℕ∞) ≤ (φ ^ N).order :=
    MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero N hφ
  have hderiv : (1 : ℕ∞) ≤ (wderiv w φ).order :=
    MvPowerSeries.one_le_order_iff_constCoeff_eq_zero.mpr hconst
  have hprod : (N + 1 : ℕ∞) ≤ (φ ^ N * wderiv w φ).order := by
    calc
      (N + 1 : ℕ∞) = (N : ℕ∞) + 1 := by simp
      _ ≤ (φ ^ N).order + (wderiv w φ).order := add_le_add hpow hderiv
      _ ≤ (φ ^ N * wderiv w φ).order := MvPowerSeries.order_mul_ge
  have htotal : (N + 1 : ℕ∞) ≤ (a * (φ ^ N * wderiv w φ)).order := by
    calc
      (N + 1 : ℕ∞) ≤ a.order + (N + 1 : ℕ∞) := by simp
      _ ≤ a.order + (φ ^ N * wderiv w φ).order := add_le_add_right hprod a.order
      _ ≤ (a * (φ ^ N * wderiv w φ)).order := MvPowerSeries.order_mul_ge
  have hdeg : ((Finsupp.degree (R := ℕ) d : ℕ) : ℕ∞) < (N + 1 : ℕ∞) := by
    exact_mod_cast Nat.lt_succ_of_le hd
  have hz := MvPowerSeries.coeff_of_lt_order (lt_of_lt_of_le hdeg htotal)
  simpa [mul_assoc] using hz

/-- Chain rule: `Δ (f(φ)) = (Δ f)(φ) + f_v(φ) Δ φ`. -/
theorem wderiv_vcomp {n : ℕ} {w : (Fin n → ℕ) → ℂ} (hw : IsAddWeight w) {φ : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) (f : StateSeries n) :
    wderiv w (vcomp f φ) =
      vcomp (vwderiv w f) φ + vcomp (PowerSeries.derivative f) φ * wderiv w φ := by
  classical
  apply MvPowerSeries.ext
  intro d
  let N := additiveFastDegree (⇑d)
  let S : FastSeries n :=
    ∑ i ∈ Finset.range N,
      PowerSeries.coeff i (PowerSeries.derivative f) * φ ^ i
  have hdeg : Finsupp.degree d = N := by
    simp [N, additiveFastDegree, Finsupp.degree_eq_sum]
  have hleft := coeff_vcomp_finite_bound (f := f) hφ (d := d) (D := N) (by omega)
  have hfirst := coeff_vcomp_finite_bound (f := vwderiv w f) hφ
    (d := d) (D := N) (by omega)
  have hderivProduct :
      MvPowerSeries.coeff d (vcomp (PowerSeries.derivative f) φ * wderiv w φ) =
        MvPowerSeries.coeff d
          ((∑ i ∈ Finset.range (N + 1),
            PowerSeries.coeff i (PowerSeries.derivative f) * φ ^ i) * wderiv w φ) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hpd : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdegp : Finsupp.degree p.1 ≤ Finsupp.degree d := by
      have hs := congrArg Finsupp.degree hpd
      simp only [map_add] at hs
      omega
    have hpBound : additiveFastDegree (⇑p.1) ≤ N := by
      calc
        additiveFastDegree (⇑p.1) = Finsupp.degree p.1 := fastDegree_eq_finsuppDegree _
        _ ≤ Finsupp.degree d := hdegp
        _ = N := hdeg
    rw [coeff_vcomp_finite_bound (f := PowerSeries.derivative f) hφ
      (d := p.1) (D := N) hpBound]
    simp only [map_sum]
  have hSall :
      (∑ i ∈ Finset.range (N + 1),
        PowerSeries.coeff i (PowerSeries.derivative f) * φ ^ i) =
        S + PowerSeries.coeff N (PowerSeries.derivative f) * φ ^ N := by
    simp only [S, Finset.sum_range_succ]
  have htop : MvPowerSeries.coeff d
      ((PowerSeries.coeff N (PowerSeries.derivative f) * φ ^ N) * wderiv w φ) = 0 := by
    apply coeff_power_mul_wderiv_zero hw hφ
    rw [← hdeg]
  have hderivProduct' :
      MvPowerSeries.coeff d (vcomp (PowerSeries.derivative f) φ * wderiv w φ) =
        MvPowerSeries.coeff d (S * wderiv w φ) := by
    rw [hderivProduct, hSall, add_mul, map_add, htop, add_zero]
  have hpowerSum :
      (∑ m ∈ Finset.range (N + 1), PowerSeries.coeff m f * wderiv w (φ ^ m)) =
        S * wderiv w φ := by
    rw [Finset.sum_range_succ']
    have hzero : PowerSeries.coeff 0 f * wderiv w (φ ^ 0) = 0 := by
      simp only [pow_zero, wderiv_one_local hw, mul_zero]
    rw [hzero, add_zero, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [wderiv_pow_succ_local hw φ i, PowerSeries.coeff_derivative]
    push_cast
    ring
  have hfirst' : MvPowerSeries.coeff d (vcomp (vwderiv w f) φ) =
      ∑ m ∈ Finset.range (N + 1),
        MvPowerSeries.coeff d (wderiv w (PowerSeries.coeff m f) * φ ^ m) := by
    rw [hfirst]
    simp only [vwderiv, PowerSeries.coeff_mk]
  have hterm (m : ℕ) :
      w (⇑d) * MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) =
        MvPowerSeries.coeff d (wderiv w (PowerSeries.coeff m f) * φ ^ m) +
          MvPowerSeries.coeff d (PowerSeries.coeff m f * wderiv w (φ ^ m)) := by
    calc
      w (⇑d) * MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) =
          MvPowerSeries.coeff d (wderiv w (PowerSeries.coeff m f * φ ^ m)) := by
            change w (⇑d) * MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) =
              w (⇑d) * MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)
            rfl
      _ = MvPowerSeries.coeff d
          (wderiv w (PowerSeries.coeff m f) * φ ^ m +
            PowerSeries.coeff m f * wderiv w (φ ^ m)) := by
              rw [wderiv_mul_local hw]
      _ = _ := by simp [map_add]
  change w (⇑d) * MvPowerSeries.coeff d (vcomp f φ) =
    MvPowerSeries.coeff d
      (vcomp (vwderiv w f) φ + vcomp (PowerSeries.derivative f) φ * wderiv w φ)
  rw [hleft, Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun m hm => hterm m), Finset.sum_add_distrib]
  rw [← hfirst', ← map_sum, hpowerSum]
  rw [← hderivProduct']
  rw [map_add]

end Hilbert16.MixedLayers
