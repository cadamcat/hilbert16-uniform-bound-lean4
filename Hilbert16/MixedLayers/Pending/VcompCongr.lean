import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.AgreeMul
/-!
# Agreement of substitutions on lower sets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. At `μ ∈ J`, `vcomp` is a finite sum over `m ≤ deg μ` of coefficients of
`f_m * φ ^ m`. Expand each product coefficient over its antidiagonal: both factor indices lie
below `μ`, so the lower-set hypothesis gives agreement of those factors. Induction gives agreement
of powers, and then the terms of the finite sums agree. -/
/-- Substitution respects coefficient agreement on a lower set. -/
theorem AgreeOn.vcomp {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsLowerSet J) {f f' : StateSeries n}
    {φ φ' : FastSeries n}
    (hf : ∀ m, AgreeOn J (PowerSeries.coeff m f) (PowerSeries.coeff m f'))
    (hφ : AgreeOn J φ φ') : AgreeOn J (vcomp f φ) (vcomp f' φ') := by
  have agreeMul {s s' t t' : FastSeries n} (hs : AgreeOn J s s')
      (ht : AgreeOn J t t') : AgreeOn J (s * t) (s' * t') := by
    intro μ hμ
    let d := Finsupp.equivFunOnFinite.symm μ
    change MvPowerSeries.coeff d (s * t) = MvPowerSeries.coeff d (s' * t')
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hpLeft : p.1 ≤ d := Finset.HasAntidiagonal.antidiagonal.fst_le hp
    have hpRight : p.2 ≤ d := Finset.HasAntidiagonal.antidiagonal.snd_le hp
    have hLeftMem : Finsupp.equivFunOnFinite p.1 ∈ J := by
      have hpLeftFun : (p.1 : Fin n → ℕ) ≤ μ := by
        have h := Finsupp.coe_le_coe.mpr hpLeft
        simpa [d] using h
      exact hJ hpLeftFun hμ
    have hRightMem : Finsupp.equivFunOnFinite p.2 ∈ J := by
      have hpRightFun : (p.2 : Fin n → ℕ) ≤ μ := by
        have h := Finsupp.coe_le_coe.mpr hpRight
        simpa [d] using h
      exact hJ hpRightFun hμ
    have hsCoeff : MvPowerSeries.coeff p.1 s = MvPowerSeries.coeff p.1 s' := by
      simpa [cf] using hs (Finsupp.equivFunOnFinite p.1) hLeftMem
    have htCoeff : MvPowerSeries.coeff p.2 t = MvPowerSeries.coeff p.2 t' := by
      simpa [cf] using ht (Finsupp.equivFunOnFinite p.2) hRightMem
    rw [hsCoeff, htCoeff]
  intro μ hμ
  have hpow : ∀ m, AgreeOn J (φ ^ m) (φ' ^ m) := by
    intro m
    induction m with
    | zero => exact AgreeOn.refl J 1
    | succ m ih =>
        simpa [pow_succ] using agreeMul ih hφ
  change
    (∑ m ∈ Finset.range (additiveFastDegree μ + 1),
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
        (PowerSeries.coeff m f * φ ^ m)) =
    (∑ m ∈ Finset.range (additiveFastDegree μ + 1),
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
        (PowerSeries.coeff m f' * φ' ^ m))
  apply Finset.sum_congr rfl
  intro m hm
  have hterm := agreeMul (hf m) (hpow m) μ hμ
  simpa [cf, MvPowerSeries.coeff_apply] using hterm

end Hilbert16.MixedLayers
