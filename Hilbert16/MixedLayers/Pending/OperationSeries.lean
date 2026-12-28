import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.VcompTrunc
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Finite analytic operations are scalar series applied to fast series
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem additiveFastDegree_mono {n : ℕ} {d e : Fin n →₀ ℕ}
    (hde : d ≤ e) : additiveFastDegree (⇑d) ≤ additiveFastDegree (⇑e) := by
  unfold additiveFastDegree
  apply Finset.sum_le_sum
  intro i hi
  exact Finsupp.le_def.mp hde i

private theorem coeff_pow_eq_of_agree_below {n : ℕ} (N : ℕ)
    (P Q : FastSeries n)
    (hPQ : ∀ d : Fin n →₀ ℕ, additiveFastDegree (⇑d) ≤ N →
      MvPowerSeries.coeff d P = MvPowerSeries.coeff d Q) :
    ∀ j (d : Fin n →₀ ℕ), additiveFastDegree (⇑d) ≤ N →
      MvPowerSeries.coeff d (P ^ j) = MvPowerSeries.coeff d (Q ^ j) := by
  classical
  intro j
  induction j with
  | zero =>
      intro d hd
      simp
  | succ j ih =>
      intro d hd
      rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hpadd : p.1 + p.2 = d := by simpa using hp
      have hp₁ : p.1 ≤ d := by
        apply Finsupp.le_def.mpr
        intro i
        calc
          p.1 i ≤ p.1 i + p.2 i := Nat.le_add_right _ _
          _ = d i := by simpa only [Finsupp.add_apply] using congrArg (fun x : Fin n →₀ ℕ => x i) hpadd
      have hp₂ : p.2 ≤ d := by
        apply Finsupp.le_def.mpr
        intro i
        calc
          p.2 i ≤ p.1 i + p.2 i := Nat.le_add_left _ _
          _ = d i := by simpa only [Finsupp.add_apply] using congrArg (fun x : Fin n →₀ ℕ => x i) hpadd
      rw [ih p.1 (additiveFastDegree_mono hp₁ |>.trans hd), hPQ p.2
        (additiveFastDegree_mono hp₂ |>.trans hd)]

private theorem coeff_vcomp_of_le_local {n : ℕ} {f : StateSeries n} {φ : FastSeries n}
    (hφ : MvPowerSeries.constantCoeff φ = 0) {d : Fin n →₀ ℕ} {D : ℕ}
    (hD : additiveFastDegree (⇑d) ≤ D) :
    MvPowerSeries.coeff d (vcomp f φ) =
      ∑ m ∈ Finset.range (D + 1),
        MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) := by
  classical
  have hdegree (e : Fin n →₀ ℕ) : Finsupp.degree e = additiveFastDegree (⇑e) := by
    simpa [additiveFastDegree] using (Finsupp.degree_eq_sum e)
  have hpow_zero (e : Fin n →₀ ℕ) (m : ℕ)
      (hm : additiveFastDegree (⇑e) < m) :
      MvPowerSeries.coeff e (φ ^ m) = 0 := by
    apply MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent
      (f := φ) (m := 1) (d := e) (n := m)
    · simpa [hφ]
    · rw [hdegree e]
      omega
  have hprod_zero (m : ℕ) (hm : additiveFastDegree (⇑d) < m) :
      MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m) = 0 := by
    rw [MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have hpadd : p.1 + p.2 = d := by simpa using hp
    have hp₂ : p.2 ≤ d := by
      apply Finsupp.le_def.mpr
      intro i
      calc
        p.2 i ≤ p.1 i + p.2 i := Nat.le_add_left _ _
        _ = d i := by
          simpa only [Finsupp.add_apply] using
            congrArg (fun x : Fin n →₀ ℕ => x i) hpadd
    have hlt : additiveFastDegree (⇑p.2) < m :=
      (additiveFastDegree_mono hp₂).trans_lt hm
    rw [hpow_zero p.2 m hlt]
    simp
  change (∑ m ∈ Finset.range (additiveFastDegree (⇑d) + 1),
      MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)) =
    ∑ m ∈ Finset.range (D + 1),
      MvPowerSeries.coeff d (PowerSeries.coeff m f * φ ^ m)
  apply Finset.sum_subset (Finset.range_subset_range.2 (by omega)) ?_
  intro m hm hnot
  have hlt : additiveFastDegree (⇑d) < m := by
    have hnot' : ¬ m < additiveFastDegree (⇑d) + 1 := by
      intro hm'
      exact hnot (Finset.mem_range.mpr hm')
    omega
  exact hprod_zero m hlt

/- Proof sketch. Unfold `mixedCoefficientAnalytic` with `N = additiveFastDegree μ` and
`P = finiteFastPolynomial N a - C (a 0)`; `P` has zero constant term and agrees with
`ser a - C (a 0)` in degrees `≤ N` (`finiteFastPolynomial_coeff`), so the coefficient at `μ` of
`∑_{j ≤ N} C (c j) P^j` equals that of `∑_{j ≤ N} C (c j) (ser a - C (a 0))^j`, which is
`scomp c (ser a - C (a 0))` at `μ` by the zero-constant truncation formula
(`PowerSeries.coeff_mk`). -/
/-- A finite analytic operation is its Taylor series at the constant coefficient
applied to the remaining part. -/
theorem mixedCoefficientAnalytic_eq_cf {n : ℕ} (f : ℂ → ℂ) (a : (Fin n → ℕ) → ℂ)
    (μ : Fin n → ℕ) :
    mixedCoefficientAnalytic f a μ =
      cf (scomp (fun j => iteratedDeriv j f (a 0) / (j.factorial : ℂ))
        (ser a - MvPowerSeries.C (a 0))) μ := by
  classical
  let N := additiveFastDegree μ
  let d := Finsupp.equivFunOnFinite.symm μ
  let P : FastSeries n :=
    ((Hilbert16.Blueprint.Elimination.finiteFastPolynomial N a -
      MvPolynomial.C (a 0) : MvPolynomial (Fin n) ℂ) : FastSeries n)
  let Q : FastSeries n := ser a - MvPowerSeries.C (a 0)
  have hcast :
      ((Hilbert16.Blueprint.Elimination.finiteFastPolynomial N a -
        MvPolynomial.C (a 0) : MvPolynomial (Fin n) ℂ) : FastSeries n) =
        (Hilbert16.Blueprint.Elimination.finiteFastPolynomial N a : FastSeries n) -
          MvPowerSeries.C (a 0) := by
    change MvPolynomial.coeToMvPowerSeries.ringHom
        (Hilbert16.Blueprint.Elimination.finiteFastPolynomial N a -
          MvPolynomial.C (a 0)) = _
    rw [map_sub]
    simp
  have hdN : additiveFastDegree (⇑d) ≤ N := by
    simp [d, N, additiveFastDegree, Finsupp.equivFunOnFinite]
  have hPQ : ∀ e : Fin n →₀ ℕ, additiveFastDegree (⇑e) ≤ N →
      MvPowerSeries.coeff e P = MvPowerSeries.coeff e Q := by
    intro e he
    have hpoly : MvPowerSeries.coeff e
        (Hilbert16.Blueprint.Elimination.finiteFastPolynomial N a : FastSeries n) =
        MvPowerSeries.coeff e (ser a) := by
      rw [MvPolynomial.coeff_coe,
        Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
      have he' : (∑ i : Fin n, e i) ≤ N := by
        simpa [additiveFastDegree] using he
      rw [if_pos he']
      simp [ser, MvPowerSeries.coeff_apply]
    change MvPowerSeries.coeff e
        ((Hilbert16.Blueprint.Elimination.finiteFastPolynomial N a -
          MvPolynomial.C (a 0) : MvPolynomial (Fin n) ℂ) : FastSeries n) =
      MvPowerSeries.coeff e (ser a - MvPowerSeries.C (a 0))
    rw [hcast, map_sub, map_sub, hpoly]
  have hzero : MvPowerSeries.constantCoeff Q = 0 := by
    dsimp [Q]
    rw [map_sub, MvPowerSeries.constantCoeff_C]
    exact sub_eq_zero.mpr rfl
  have hcastSum :
      ((∑ j ∈ Finset.range (N + 1),
        MvPolynomial.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) *
          (Hilbert16.Blueprint.Elimination.finiteFastPolynomial N a -
            MvPolynomial.C (a 0)) ^ j : MvPolynomial (Fin n) ℂ) : FastSeries n) =
        ∑ j ∈ Finset.range (N + 1),
          MvPowerSeries.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) * P ^ j := by
    change MvPolynomial.coeToMvPowerSeries.ringHom _ = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul, map_pow, map_sub]
    simp only [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
    rw [← hcast]
  have hpolySum : mixedCoefficientAnalytic f a μ =
      MvPowerSeries.coeff d
        (∑ j ∈ Finset.range (N + 1),
          MvPowerSeries.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) * P ^ j) := by
    dsimp [mixedCoefficientAnalytic, N, d]
    rw [← MvPolynomial.coeff_coe, hcastSum]
  rw [hpolySum]
  have hseriesSum : MvPowerSeries.coeff d
      (∑ j ∈ Finset.range (N + 1),
        MvPowerSeries.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) * P ^ j) =
      MvPowerSeries.coeff d
      (∑ j ∈ Finset.range (N + 1),
        MvPowerSeries.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) * Q ^ j) := by
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [MvPowerSeries.coeff_C_mul]
    rw [MvPowerSeries.coeff_C_mul]
    rw [coeff_pow_eq_of_agree_below N P Q hPQ j d hdN]
  rw [hseriesSum]
  change MvPowerSeries.coeff d
      (∑ j ∈ Finset.range (N + 1),
        MvPowerSeries.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ)) * Q ^ j) =
      MvPowerSeries.coeff d
        (vcomp (PowerSeries.mk fun j =>
          MvPowerSeries.C (iteratedDeriv j f (a 0) / (j.factorial : ℂ))) Q)
  rw [coeff_vcomp_of_le_local hzero (d := d) (D := N) hdN]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp [PowerSeries.coeff_mk]

end Hilbert16.MixedLayers
