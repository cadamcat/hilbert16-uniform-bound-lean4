import Hilbert16.MixedLayers.FastSeries
/-!
# Agreement of products on lower sets
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. At `μ ∈ J`, `MvPowerSeries.coeff_mul` writes the coefficient as a sum over the
antidiagonal of `equivFunOnFinite.symm μ`; every pair `(p, q)` has `⇑p ≤ μ`, `⇑q ≤ μ`, hence
`⇑p, ⇑q ∈ J` (`hJ`), where the factors agree (`hs`, `ht`, unfolding `cf`,
`Finsupp.equivFunOnFinite_symm_coe`). -/
/-- Products respect coefficient agreement on a lower set. -/
theorem AgreeOn.mul {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsLowerSet J) {s s' t t' : FastSeries n}
    (hs : AgreeOn J s s') (ht : AgreeOn J t t') : AgreeOn J (s * t) (s' * t') := by
  intro μ hμ
  simp only [cf]
  rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp_sum : p.1 + p.2 = Finsupp.equivFunOnFinite.symm μ := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have h1_le : ⇑p.1 ≤ μ := by
    intro i
    have := congr_fun (congr_arg DFunLike.coe hp_sum) i
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_equivFunOnFinite_symm] at this
    exact this ▸ Nat.le_add_right (p.1 i) (p.2 i)
  have h2_le : ⇑p.2 ≤ μ := by
    intro i
    have := congr_fun (congr_arg DFunLike.coe hp_sum) i
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_equivFunOnFinite_symm] at this
    exact this ▸ Nat.le_add_left (p.2 i) (p.1 i)
  have hp1_J : ⇑p.1 ∈ J := hJ h1_le hμ
  have hp2_J : ⇑p.2 ∈ J := hJ h2_le hμ
  have hs1 : MvPowerSeries.coeff p.1 s = MvPowerSeries.coeff p.1 s' := by
    have hs' := hs (⇑p.1) hp1_J
    simpa [cf, Finsupp.equivFunOnFinite_symm_coe] using hs'
  have ht1 : MvPowerSeries.coeff p.2 t = MvPowerSeries.coeff p.2 t' := by
    have ht' := ht (⇑p.2) hp2_J
    simpa [cf, Finsupp.equivFunOnFinite_symm_coe] using ht'
  rw [hs1, ht1]

end Hilbert16.MixedLayers
