import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.MixedLayers.FastSeries
/-!
# Kernel of a diagonal operator with a nilpotent perturbation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Strong induction on `additiveFastDegree μ` for `μ ∈ J`. The coefficient of
`wderiv w X + C a * X + b * X` at `μ` is `(w μ + a) * cf X μ + ∑_{κ + κ' = μ} cf b κ * cf X κ'`
(`cf_wderiv`, `MvPowerSeries.coeff_C_mul`, `MvPowerSeries.coeff_mul`). The term `κ = 0` vanishes
(`hb`); every other term has `κ' < μ`, so `κ' ∈ J` (`hJ`) of smaller degree and `cf X κ' = 0`
by induction. Hence `(w μ + a) * cf X μ = 0` and `hdiv` gives `cf X μ = 0`. -/
/-- If `w μ + a` never vanishes on a lower set `J` and `b` has no constant term, the
operator `X ↦ wderiv w X + a X + b X` is injective on `J`. -/
theorem agreeOn_zero_of_diagonal {n : ℕ} {J : Set (Fin n → ℕ)} (hJ : IsLowerSet J)
    {w : (Fin n → ℕ) → ℂ} {a : ℂ} {b X : FastSeries n}
    (hb : MvPowerSeries.constantCoeff b = 0) (hdiv : ∀ μ ∈ J, w μ + a ≠ 0)
    (h : AgreeOn J (wderiv w X + MvPowerSeries.C a * X + b * X) 0) : AgreeOn J X 0 := by
  classical
  suffices hzero : ∀ d : ℕ, ∀ μ : Fin n → ℕ, additiveFastDegree μ = d → μ ∈ J →
      cf X μ = 0 by
    intro μ hμ
    exact hzero _ μ rfl hμ
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro μ hdeg hμ
    have hadd (s t : FastSeries n) : cf (s + t) μ = cf s μ + cf t μ := by
      simp only [cf, map_add]
    have hlin : cf (wderiv w X + MvPowerSeries.C a * X + b * X) μ =
        cf (wderiv w X) μ + cf (MvPowerSeries.C a * X) μ + cf (b * X) μ := by
      rw [hadd, hadd]
    have hcoef : (w μ + a) * cf X μ + cf (b * X) μ = 0 := by
      have hC : cf (MvPowerSeries.C a * X) μ = a * cf X μ := by
        change MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ)
            (MvPowerSeries.C a * X) =
          a * MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm μ) X
        rw [MvPowerSeries.coeff_C_mul]
      have he' : w μ * cf X μ + a * cf X μ + cf (b * X) μ = 0 := by
        have he := h μ hμ
        rw [hlin, cf_wderiv, hC] at he
        simpa [cf] using he
      convert he' using 1 <;> ring
    have hprod : cf (b * X) μ = 0 := by
      rw [cf, MvPowerSeries.coeff_mul]
      apply Finset.sum_eq_zero
      intro p hp
      rcases p with ⟨p, q⟩
      have hpadd : p + q = Finsupp.equivFunOnFinite.symm μ :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hpzero : p = 0
      · subst p
        have hb0 : MvPowerSeries.coeff 0 b = 0 := by
          change MvPowerSeries.coeff 0 b = 0 at hb
          exact hb
        simp [hb0]
      · let κ := Finsupp.equivFunOnFinite p
        let ν := Finsupp.equivFunOnFinite q
        have hpaddFun : κ + ν = μ := by
          funext i
          have hi := congrArg (fun r : Fin n →₀ ℕ => r i) hpadd
          simpa [κ, ν] using hi
        have hνμ : ν ≤ μ := by
          intro i
          calc
            ν i ≤ κ i + ν i := Nat.le_add_left (ν i) (κ i)
            _ = μ i := by simpa using congrFun hpaddFun i
        have hκne : κ ≠ 0 := by
          intro hκ
          apply hpzero
          have hpEq : p = 0 := by
            ext i
            have hi := congrFun hκ i
            simpa [κ] using hi
          exact hpEq
        have hκpos : 0 < additiveFastDegree κ := by
          have hcoord : ∃ i, κ i ≠ 0 := by
            by_contra hx
            push_neg at hx
            apply hκne
            funext i
            exact hx i
          obtain ⟨i, hi⟩ := hcoord
          have hi' : 0 < κ i := Nat.pos_of_ne_zero hi
          exact lt_of_lt_of_le hi' (Finset.single_le_sum (fun j _ => Nat.zero_le (κ j))
            (Finset.mem_univ i))
        have hdegAdd : additiveFastDegree κ + additiveFastDegree ν = additiveFastDegree μ := by
          unfold additiveFastDegree
          rw [← hpaddFun]
          simp only [Pi.add_apply]
          rw [Finset.sum_add_distrib]
        have hνlt : additiveFastDegree ν < d := by
          rw [← hdeg, ← hdegAdd]
          omega
        have hνJ : ν ∈ J := hJ hνμ hμ
        have hνX : cf X ν = 0 := ih (additiveFastDegree ν) hνlt ν rfl hνJ
        have hq : MvPowerSeries.coeff q X = 0 := by
          simpa [cf, ν] using hνX
        simp [hq]
    have hdiag : (w μ + a) * cf X μ = 0 := by
      rw [hprod, add_zero] at hcoef
      exact hcoef
    exact (mul_eq_zero.mp hdiag).resolve_left (hdiv μ hμ)

end Hilbert16.MixedLayers
