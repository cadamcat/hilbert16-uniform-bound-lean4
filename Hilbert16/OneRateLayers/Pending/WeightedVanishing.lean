import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.NormalResidualDefs
/-!
# Vanishing of low weighted-degree Taylor coefficients
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/- Proof sketch. Fix `ε ∈ (0, 1]`. `Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le` with center `0`, radii `r i = ε ^ w i * ρ > 0` and bound `M = C * ε ^ (K + 1)` (from `hbound`, which also gives the polydisc inside `U`) yields `‖multiTaylorCoefficient g α‖ ≤ C ε ^ (K + 1) ∏ i (ε ^ w i ρ)⁻¹ ^ α i = C ρ⁻¹ ^ |α| * ε ^ (K + 1 - ∑ i, w i * α i) ≤ C' * ε` using `∑ w i α i ≤ K` and `ε ≤ 1` (`C' = |C| ρ⁻¹ ^ |α|`). Since `ε > 0` is arbitrary, the coefficient is `0` (`le_of_forall_pos_lt_add` or a limit `ε → 0+`). -/
/-- If an analytic function is of order `ε ^ (K + 1)` on the weighted polydiscs of radii `ε ^ w i * ρ`, its Taylor coefficients of weighted degree at most `K` vanish. -/
theorem multiTaylorCoefficient_eq_zero_of_weighted {m : ℕ} {U : Set (ComplexSpace m)}
    {g : ComplexSpace m → ℂ} (hg : AnalyticOnNhd ℂ g U) (w : Fin m → ℕ) (K : ℕ) {ρ C : ℝ}
    (hρ : 0 < ρ)
    (hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : ComplexSpace m, (∀ i, ‖y i‖ ≤ ε ^ w i * ρ) →
      y ∈ U ∧ ‖g y‖ ≤ C * ε ^ (K + 1))
    {α : Fin m → ℕ} (hα : ∑ i, w i * α i ≤ K) :
    multiTaylorCoefficient g α = 0 := by
  let e : ℕ := ∑ i, w i * α i
  let A : ℝ := ∏ i, ρ⁻¹ ^ α i
  have heK : e ≤ K := hα
  have hA_nonneg : 0 ≤ A := by
    positivity [A]
  have hC_nonneg : 0 ≤ C := by
    have h := (hbound 1 one_pos (by norm_num) 0 (by intro i; simpa using hρ.le)).2
    exact le_trans (norm_nonneg _) (by simpa using h)
  have hfactor : ∀ ε : ℝ, 0 < ε →
      (∏ i : Fin m, (ε ^ w i * ρ)⁻¹ ^ α i) = A * (ε ^ e)⁻¹ := by
    intro ε hε
    calc
      (∏ i : Fin m, (ε ^ w i * ρ)⁻¹ ^ α i) =
          ∏ i : Fin m, ((ε ^ (w i * α i))⁻¹ * (ρ⁻¹ ^ α i)) := by
        apply Finset.prod_congr rfl
        intro i hi
        rw [mul_inv, mul_pow, inv_pow, pow_mul]
      _ = (∏ i : Fin m, (ε ^ (w i * α i))⁻¹) *
            (∏ i : Fin m, ρ⁻¹ ^ α i) := by
        rw [Finset.prod_mul_distrib]
      _ = (∏ i : Fin m, ε ^ (w i * α i))⁻¹ *
            (∏ i : Fin m, ρ⁻¹ ^ α i) := by
        rw [Finset.prod_inv_distrib]
      _ = (ε ^ e)⁻¹ * A := by
        rw [Finset.prod_pow_eq_pow_sum]
      _ = A * (ε ^ e)⁻¹ := by ring
  have hcoefBound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖multiTaylorCoefficient g α‖ ≤ (C * A) * ε := by
    intro ε hε hε1
    let r : Fin m → ℝ := fun i => ε ^ w i * ρ
    have hr : ∀ i, 0 < r i := fun i => mul_pos (pow_pos hε _) hρ
    have hU : ∀ y : ComplexSpace m, (∀ i, ‖y i - (0 : ℂ)‖ ≤ r i) → y ∈ U := by
      intro y hy
      apply (hbound ε hε hε1 y ?_).1
      intro i
      simpa [r, sub_zero] using hy i
    have hM : ∀ y : ComplexSpace m, (∀ i, ‖y i - (0 : ℂ)‖ ≤ r i) →
        ‖g y‖ ≤ C * ε ^ (K + 1) := by
      intro y hy
      apply (hbound ε hε hε1 y ?_).2
      intro i
      simpa [r, sub_zero] using hy i
    have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
      (f := g) (U := U) hg (c := 0) (r := r) hr hU
      (M := C * ε ^ (K + 1)) hM α
    have hcoeff : ‖multiTaylorCoefficient g α‖ ≤
        C * ε ^ (K + 1) * ∏ i : Fin m, (ε ^ w i * ρ)⁻¹ ^ α i := by
      simpa [multiTaylorCoefficient, r, sub_zero] using hjet
    have hepow : e ≤ K + 1 := by omega
    have hpow : ε ^ (K + 1 - e) ≤ ε := by
      calc
        ε ^ (K + 1 - e) = ε ^ (1 + (K + 1 - e - 1)) := by congr 1 <;> omega
        _ = ε * ε ^ (K + 1 - e - 1) := by rw [pow_add, pow_one]
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) hε.le
        _ = ε := by simp
    calc
      ‖multiTaylorCoefficient g α‖ ≤
          C * ε ^ (K + 1) * ∏ i : Fin m, (ε ^ w i * ρ)⁻¹ ^ α i := hcoeff
      _ = (C * A) * (ε ^ (K + 1) * (ε ^ e)⁻¹) := by
        rw [hfactor ε hε]
        ring
      _ = (C * A) * ε ^ (K + 1 - e) := by
        rw [← pow_sub₀ ε (ne_of_gt hε) hepow]
      _ ≤ (C * A) * ε :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC_nonneg hA_nonneg)
  have hD_nonneg : 0 ≤ C * A := mul_nonneg hC_nonneg hA_nonneg
  have hnorm : ‖multiTaylorCoefficient g α‖ ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    let ε := min 1 (δ / (C * A + 1))
    have hden : 0 < C * A + 1 := by linarith
    have hε : 0 < ε := lt_min one_pos (div_pos hδ hden)
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε ≤ δ / (C * A + 1) := min_le_right _ _
    have hratio : (C * A) / (C * A + 1) ≤ 1 := by
      apply (div_le_iff₀ hden).2
      linarith
    simpa only [zero_add] using
      (calc
        ‖multiTaylorCoefficient g α‖ ≤ (C * A) * ε := hcoefBound ε hε hε1
        _ ≤ (C * A) * (δ / (C * A + 1)) :=
          mul_le_mul_of_nonneg_left hε2 hD_nonneg
        _ = δ * ((C * A) / (C * A + 1)) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left hratio hδ.le
        _ = δ := by simp)
  exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))

end Hilbert16.OneRateLayers
