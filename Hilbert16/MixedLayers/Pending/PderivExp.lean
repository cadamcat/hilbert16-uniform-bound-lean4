import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompTrunc
/-!
# Partial derivatives of exponentials
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem expCoeff_succ (m : ℕ) :
    expCoeff (m + 1) * ((m + 1 : ℕ) : ℂ) = expCoeff m := by
  simp [expCoeff, Nat.factorial_succ]
  field_simp

private theorem expTerm_pderiv {n : ℕ} (i : Fin n) (ψ : FastSeries n) (m : ℕ) :
    MvPowerSeries.pderiv i (MvPowerSeries.C (expCoeff (m + 1)) * ψ ^ (m + 1)) =
      (MvPowerSeries.C (expCoeff m) * ψ ^ m) * MvPowerSeries.pderiv i ψ := by
  rw [(MvPowerSeries.pderiv i).leibniz, MvPowerSeries.pderiv_C]
  simp only [smul_zero, add_zero]
  rw [MvPowerSeries.pderiv_pow]
  simp only [Nat.succ_sub_one, smul_eq_mul]
  have hcast : (↑(m + 1) : MvPowerSeries (Fin n) ℂ) = MvPowerSeries.C ((m + 1 : ℕ) : ℂ) := by
    simp
  rw [hcast]
  calc
    MvPowerSeries.C (expCoeff (m + 1)) *
        (MvPowerSeries.C ((m + 1 : ℕ) : ℂ) * ψ ^ m * MvPowerSeries.pderiv i ψ) =
      (MvPowerSeries.C (expCoeff (m + 1)) * MvPowerSeries.C ((m + 1 : ℕ) : ℂ)) *
          ψ ^ m * MvPowerSeries.pderiv i ψ := by ring
    _ = MvPowerSeries.C (expCoeff (m + 1) * ((m + 1 : ℕ) : ℂ)) *
          ψ ^ m * MvPowerSeries.pderiv i ψ := by rw [← map_mul]
    _ = MvPowerSeries.C (expCoeff m) * ψ ^ m * MvPowerSeries.pderiv i ψ := by
        rw [expCoeff_succ]

private theorem expPartial_succ {n : ℕ} (ψ : FastSeries n) (N : ℕ) :
    (∑ m ∈ Finset.range (N + 2), MvPowerSeries.C (expCoeff m) * ψ ^ m) =
      (∑ m ∈ Finset.range (N + 1), MvPowerSeries.C (expCoeff m) * ψ ^ m) +
        MvPowerSeries.C (expCoeff (N + 1)) * ψ ^ (N + 1) := by
  simp [Finset.sum_range_succ]

private theorem expPartial_pderiv {n : ℕ} (i : Fin n) (ψ : FastSeries n) (N : ℕ) :
    MvPowerSeries.pderiv i
        (∑ m ∈ Finset.range (N + 2), MvPowerSeries.C (expCoeff m) * ψ ^ m) =
      (∑ m ∈ Finset.range (N + 1), MvPowerSeries.C (expCoeff m) * ψ ^ m) *
        MvPowerSeries.pderiv i ψ := by
  induction N with
  | zero =>
      rw [expPartial_succ ψ 0, (MvPowerSeries.pderiv i).map_add, expTerm_pderiv]
      simp [expCoeff]
  | succ N ih =>
      have hsL : (∑ m ∈ Finset.range (N + 3), MvPowerSeries.C (expCoeff m) * ψ ^ m) =
          (∑ m ∈ Finset.range (N + 2), MvPowerSeries.C (expCoeff m) * ψ ^ m) +
            MvPowerSeries.C (expCoeff (N + 2)) * ψ ^ (N + 2) := by
        simpa [Nat.add_assoc] using expPartial_succ ψ (N + 1)
      have hsR : (∑ m ∈ Finset.range (N + 2), MvPowerSeries.C (expCoeff m) * ψ ^ m) =
          (∑ m ∈ Finset.range (N + 1), MvPowerSeries.C (expCoeff m) * ψ ^ m) +
            MvPowerSeries.C (expCoeff (N + 1)) * ψ ^ (N + 1) := expPartial_succ ψ N
      rw [hsL, (MvPowerSeries.pderiv i).map_add, ih, hsR, expTerm_pderiv, add_mul]

private theorem coeff_scomp_expPartial {n : ℕ} {ψ : FastSeries n}
    (hψ : MvPowerSeries.constantCoeff ψ = 0) (d : Fin n →₀ ℕ) (N : ℕ)
    (hN : additiveFastDegree (⇑d) ≤ N) :
    MvPowerSeries.coeff d (scomp expCoeff ψ) =
      MvPowerSeries.coeff d
        (∑ m ∈ Finset.range (N + 1), MvPowerSeries.C (expCoeff m) * ψ ^ m) := by
  have hdegree : additiveFastDegree (⇑d) = Finsupp.degree d := by
    simp [additiveFastDegree, Finsupp.degree_eq_sum]
  have hbound : Finsupp.degree d ≤ N := by rw [← hdegree]; exact hN
  have hsubset : Finset.range (Finsupp.degree d + 1) ⊆ Finset.range (N + 1) :=
    Finset.range_mono (Nat.succ_le_succ hbound)
  have hzero (m : ℕ) (hm : Finsupp.degree d < m) :
      MvPowerSeries.coeff d (MvPowerSeries.C (expCoeff m) * ψ ^ m) = 0 := by
    rw [MvPowerSeries.coeff_C_mul]
    have hpow : MvPowerSeries.coeff d (ψ ^ m) = 0 :=
      MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (f := ψ) (m := 1)
        (by simp [hψ]) (by omega)
    rw [hpow, mul_zero]
  change
    (∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
      MvPowerSeries.coeff d
        (PowerSeries.coeff m (PowerSeries.mk fun j => MvPowerSeries.C (expCoeff j)) * ψ ^ m)) =
      MvPowerSeries.coeff d
        (∑ m ∈ Finset.range (N + 1), MvPowerSeries.C (expCoeff m) * ψ ^ m)
  simp only [PowerSeries.coeff_mk, map_sum]
  rw [hdegree]
  apply Finset.sum_subset hsubset
  intro m hm hnot
  apply hzero m
  simp only [Finset.mem_range] at hm hnot
  omega

private theorem coeff_mul_congr_left {n : ℕ} {f g q : FastSeries n}
    {d : Fin n →₀ ℕ} (h : ∀ e, e ≤ d → MvPowerSeries.coeff e f = MvPowerSeries.coeff e g) :
    MvPowerSeries.coeff d (f * q) = MvPowerSeries.coeff d (g * q) := by
  classical
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p.1 + p.2 = d := by
    simpa only [Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_antidiagonal] using hp
  rw [h p.1 (by rw [← hp', le_add_iff_nonneg_right]; exact zero_le)]

/- Proof sketch. For an index `d`, the defining sum for `scomp` can be extended
through any cutoff `N ≥ Finsupp.degree d`: every added term vanishes because
`ψ` has zero constant term, so `ψ^m` has no coefficients below degree `m`.
The derivative coefficient at `d` reads `scomp` at `d + single i 1`, so use
cutoff `Finsupp.degree d + 1`. The finite sum through that degree differentiates
to the sum through `Finsupp.degree d`, by the Leibniz rule and
`expCoeff (m + 1) * (m + 1) = expCoeff m`. Multiplication reads only indices `e ≤ d`, where `scomp` agrees with this shorter finite sum. -/
/-- `∂ exp ψ = exp ψ · ∂ ψ` for a series without constant term. -/
theorem pderiv_expSeries {n : ℕ} (i : Fin n) {ψ : FastSeries n}
    (hψ : MvPowerSeries.constantCoeff ψ = 0) :
    MvPowerSeries.pderiv i (scomp expCoeff ψ) = scomp expCoeff ψ * MvPowerSeries.pderiv i ψ := by
  classical
  ext d
  have hdeg (e : Fin n →₀ ℕ) : additiveFastDegree (⇑e) = Finsupp.degree e := by
    simp [additiveFastDegree, Finsupp.degree_eq_sum]
  let e : Fin n →₀ ℕ := d + Finsupp.single i 1
  have hshift : additiveFastDegree (⇑e) = Finsupp.degree d + 1 := by
    calc
      additiveFastDegree (⇑e) = Finsupp.degree e := hdeg e
      _ = Finsupp.degree d + 1 := by
        simp [e, Finsupp.degree_eq_sum, Finset.sum_add_distrib, Finsupp.single_apply]
  have hc := coeff_scomp_expPartial hψ e (Finsupp.degree d + 1) (by rw [hshift])
  have hcoeff_le : ∀ e, e ≤ d → MvPowerSeries.coeff e (scomp expCoeff ψ) =
      MvPowerSeries.coeff e
        (∑ m ∈ Finset.range (Finsupp.degree d + 1), MvPowerSeries.C (expCoeff m) * ψ ^ m) := by
    intro e he
    apply coeff_scomp_expPartial hψ
    rw [hdeg]
    exact Finsupp.degree_mono he
  calc
    MvPowerSeries.coeff d (MvPowerSeries.pderiv i (scomp expCoeff ψ)) =
        MvPowerSeries.coeff d
          (MvPowerSeries.pderiv i
            (∑ m ∈ Finset.range (Finsupp.degree d + 2), MvPowerSeries.C (expCoeff m) * ψ ^ m)) := by
      rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, hc]
    _ = MvPowerSeries.coeff d
          ((∑ m ∈ Finset.range (Finsupp.degree d + 1), MvPowerSeries.C (expCoeff m) * ψ ^ m) *
            MvPowerSeries.pderiv i ψ) := by
      rw [expPartial_pderiv]
    _ = MvPowerSeries.coeff d (scomp expCoeff ψ * MvPowerSeries.pderiv i ψ) := by
      symm
      exact coeff_mul_congr_left hcoeff_le

end Hilbert16.MixedLayers
