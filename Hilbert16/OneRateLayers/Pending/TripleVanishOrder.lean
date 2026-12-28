import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.TripleCoefficients
/-!
# Vanishing of inverse-clock coefficients from an order bound
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. For `0 < t < δ` apply `Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le` at the centre `0` with radii `![ρ / 2, ρ / 2, t]` (the closed polydisc lies in the open one, hence in `U`) and the bound `max C 0 * t ^ J` from `hC`. This gives `‖tripleCoefficient f α‖ ≤ max C 0 * t ^ J * (2 / ρ) ^ (α 0 + α 1) * t⁻¹ ^ (α 2) = const * t ^ (J - α 2)` with `J - α 2 ≥ 1`; let `t → 0+` (or argue by contradiction choosing `t` small) to get `‖tripleCoefficient f α‖ = 0`. -/
/-- If a function of three variables is bounded by a constant times the `J`-th power of the last variable on a polydisc, its Taylor coefficients of degree below `J` in the last variable vanish. -/
theorem tripleCoefficient_eq_zero_of_order {f : ComplexSpace 3 → ℂ} {U : Set (ComplexSpace 3)}
    (hf : AnalyticOnNhd ℂ f U) {ρ δ C : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) {J : ℕ}
    (hU : ∀ y : ComplexSpace 3, ‖y 0‖ < ρ → ‖y 1‖ < ρ → ‖y 2‖ < δ → y ∈ U)
    (hC : ∀ y : ComplexSpace 3, ‖y 0‖ < ρ → ‖y 1‖ < ρ → ‖y 2‖ < δ → ‖f y‖ ≤ C * ‖y 2‖ ^ J)
    {α : Fin 3 → ℕ} (hα : α 2 < J) : tripleCoefficient f α = 0 := by
  apply norm_eq_zero.mp
  by_contra hne
  have hcoeff_ne : tripleCoefficient f α ≠ 0 := by
    intro h
    exact hne (by simp [h])
  let q : ℝ := ‖tripleCoefficient f α‖
  have hq : 0 < q := norm_pos_iff.mpr hcoeff_ne
  let A : ℝ := max C 0 * (2 / ρ) ^ (α 0 + α 1)
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  let t : ℝ := min (δ / 2) (min (1 / 2) (q / (A + 1) / 2))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have htδ : t < δ := by
    dsimp [t]
    have : δ / 2 < δ := by linarith
    exact (min_le_left _ _).trans_lt this
  have ht1 : t ≤ 1 := by
    dsimp [t]
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have htq : t < q / (A + 1) := by
    have ht' : t ≤ q / (A + 1) / 2 := by
      dsimp [t]
      exact (min_le_right _ _).trans (min_le_right _ _)
    have hqdiv : 0 < q / (A + 1) := div_pos hq (by linarith)
    linarith
  let r : Fin 3 → ℝ := fun i => if i.val = 2 then t else ρ / 2
  have hr : ∀ i : Fin 3, 0 < r i := by
    intro i
    fin_cases i <;> simp [r] <;> positivity
  have hclosed : ∀ y : ComplexSpace 3, (∀ i, ‖y i - (0 : ℂ)‖ ≤ r i) → y ∈ U := by
    intro y hy
    have hy0 : ‖y 0‖ ≤ ρ / 2 := by simpa [r] using hy 0
    have hy1 : ‖y 1‖ ≤ ρ / 2 := by simpa [r] using hy 1
    have hy2 : ‖y 2‖ ≤ t := by simpa [r] using hy 2
    apply hU y
    · linarith
    · linarith
    · exact lt_of_le_of_lt hy2 htδ
  have hbound : ∀ y : ComplexSpace 3, (∀ i, ‖y i - (0 : ℂ)‖ ≤ r i) →
      ‖f y‖ ≤ max C 0 * t ^ J := by
    intro y hy
    have hy0 : ‖y 0‖ ≤ ρ / 2 := by simpa [r] using hy 0
    have hy1 : ‖y 1‖ ≤ ρ / 2 := by simpa [r] using hy 1
    have hy2 : ‖y 2‖ ≤ t := by simpa [r] using hy 2
    have hy0' : ‖y 0‖ < ρ := by linarith
    have hy1' : ‖y 1‖ < ρ := by linarith
    have hy2' : ‖y 2‖ < δ := lt_of_le_of_lt hy2 htδ
    have hC' := hC y hy0' hy1' hy2'
    have hpow : 0 ≤ ‖y 2‖ ^ J := by positivity
    have hpow' : ‖y 2‖ ^ J ≤ t ^ J :=
      pow_le_pow_left₀ (norm_nonneg _) hy2 J
    calc
      ‖f y‖ ≤ C * ‖y 2‖ ^ J := hC'
      _ ≤ max C 0 * ‖y 2‖ ^ J := mul_le_mul_of_nonneg_right (le_max_left C 0) hpow
      _ ≤ max C 0 * t ^ J := mul_le_mul_of_nonneg_left hpow' (le_max_right C 0)
  have hest := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
    (n := 3) (f := f) (U := U) hf (c := 0) hr hclosed hbound α
  have hcoef : q ≤ (max C 0 * t ^ J) * ∏ i : Fin 3, (r i)⁻¹ ^ α i := by
    simpa [q, tripleCoefficient] using hest
  have hinv : (ρ / 2)⁻¹ = 2 / ρ := by
    field_simp [ne_of_gt hρ]
  have hprod : ∏ i : Fin 3, (r i)⁻¹ ^ α i =
      (2 / ρ) ^ (α 0 + α 1) * t⁻¹ ^ α 2 := by
    calc
      ∏ i : Fin 3, (r i)⁻¹ ^ α i =
          (t ^ α 2)⁻¹ * ((ρ / 2) ^ α 1)⁻¹ * ((ρ / 2) ^ α 0)⁻¹ := by
        simp [Fin.prod_univ_succ, r]
      _ = t⁻¹ ^ α 2 * (2 / ρ) ^ α 1 * (2 / ρ) ^ α 0 := by
        rw [← inv_pow, ← inv_pow, ← inv_pow, hinv]
      _ = (2 / ρ) ^ (α 0 + α 1) * t⁻¹ ^ α 2 := by
        rw [pow_add]
        ring
  have hpowcancel : t ^ J * t⁻¹ ^ α 2 = t ^ (J - α 2) := by
    calc
      t ^ J * t⁻¹ ^ α 2 = t ^ J * (t ^ α 2)⁻¹ := by rw [← inv_pow]
      _ = t ^ (J - α 2) := (pow_sub₀ t ht.ne' (Nat.le_of_lt hα)).symm
  have hcoef' : q ≤ A * t ^ (J - α 2) := by
    calc
      q ≤ (max C 0 * t ^ J) * ∏ i : Fin 3, (r i)⁻¹ ^ α i := hcoef
      _ = A * t ^ (J - α 2) := by
        rw [hprod]
        dsimp [A]
        calc
          (max C 0 * t ^ J) * ((2 / ρ) ^ (α 0 + α 1) * t⁻¹ ^ α 2) =
              (max C 0 * (2 / ρ) ^ (α 0 + α 1)) * (t ^ J * t⁻¹ ^ α 2) := by ring
          _ = _ := by rw [hpowcancel]
  have hk : 1 ≤ J - α 2 := by omega
  have hsmall : t ^ (J - α 2) ≤ t := by
    have hk' : J - α 2 = (J - α 2 - 1) + 1 := by omega
    rw [hk', pow_succ]
    exact mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le ht1)
  have hAt : A * t < q := by
    calc
      A * t ≤ (A + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
      _ < (A + 1) * (q / (A + 1)) := mul_lt_mul_of_pos_left htq (by linarith)
      _ = q := by field_simp [show A + 1 ≠ 0 by linarith]
  have : q ≤ A * t := (hcoef'.trans (mul_le_mul_of_nonneg_left hsmall hA))
  linarith

end Hilbert16.OneRateLayers
