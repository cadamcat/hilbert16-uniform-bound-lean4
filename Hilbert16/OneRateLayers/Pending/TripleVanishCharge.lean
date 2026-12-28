import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.MixedLayers.PolydiscCauchy
import Hilbert16.OneRateLayers.TripleCoefficients
/-!
# Vanishing of low-charge coefficients from a charge bound
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem real_eq_zero_of_all_small_pow_bounds {a B δ : ℝ} {n : ℕ}
    (ha : 0 ≤ a) (hB : 0 ≤ B) (hδ : 0 < δ) (hn : 0 < n)
    (hbound : ∀ t : ℝ, 0 < t → t < δ → a ≤ B * t ^ n) : a = 0 := by
  by_contra hne
  have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
  let t := min (min (δ / 2) 1) (a / (2 * (B + 1)))
  have ht : 0 < t := by
    dsimp [t]
    positivity
  have hte : t < δ := by
    have hle : t ≤ δ / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have htA : t ≤ a / (2 * (B + 1)) := min_le_right _ _
  have hpow : t ^ n ≤ t := by
    cases n with
    | zero => omega
    | succ m =>
      rw [pow_succ]
      have hm : t ^ m ≤ 1 := by
        calc
          t ^ m ≤ 1 ^ m := pow_le_pow_left₀ ht.le ht1 m
          _ = 1 := one_pow _
      calc
        t ^ m * t ≤ 1 * t := mul_le_mul_of_nonneg_right hm ht.le
        _ = t := by ring
  have hcoeff : B / (2 * (B + 1)) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by positivity : 0 < 2 * (B + 1)) (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have hmul : B * t ≤ a / 2 := by
    calc
      B * t ≤ B * (a / (2 * (B + 1))) := mul_le_mul_of_nonneg_left htA hB
      _ = (B / (2 * (B + 1))) * a := by field_simp
      _ ≤ (1 / 2 : ℝ) * a := mul_le_mul_of_nonneg_right hcoeff ha'.le
      _ = a / 2 := by ring
  have hsmall := hbound t ht hte
  have : a < a := by
    calc
      a ≤ B * t ^ n := hsmall
      _ ≤ B * t := mul_le_mul_of_nonneg_left hpow hB
      _ ≤ a / 2 := hmul
      _ < a := by linarith
  exact (lt_irrefl a) this

/- Proof sketch. For `0 < t < ε` apply `Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le` at the centre `0` with radii `![t, t, ε / 2]` and the bound `max C 0 * t ^ (K + 1)` (on the closed polydisc `max ‖y 0‖ ‖y 1‖ ≤ t`). This gives `‖tripleCoefficient f α‖ ≤ max C 0 * t ^ (K + 1) * t⁻¹ ^ (α 0 + α 1) * (2 / ε) ^ (α 2) = const * t ^ (K + 1 - (α 0 + α 1))`, exponent `≥ 1`; let `t → 0+`. -/
/-- If a function of three variables is bounded by a constant times the `(K + 1)`-st power of the larger of its first two variables on a small cube, its Taylor coefficients of total degree at most `K` in the first two variables vanish. -/
theorem tripleCoefficient_eq_zero_of_charge {f : ComplexSpace 3 → ℂ} {U : Set (ComplexSpace 3)}
    (hf : AnalyticOnNhd ℂ f U) {ε C : ℝ} (hε : 0 < ε) {K : ℕ}
    (hU : ∀ y : ComplexSpace 3, ‖y 0‖ < ε → ‖y 1‖ < ε → ‖y 2‖ < ε → y ∈ U)
    (hC : ∀ y : ComplexSpace 3, ‖y 0‖ < ε → ‖y 1‖ < ε → ‖y 2‖ < ε →
      ‖f y‖ ≤ C * (max ‖y 0‖ ‖y 1‖) ^ (K + 1))
    {α : Fin 3 → ℕ} (hα : α 0 + α 1 ≤ K) : tripleCoefficient f α = 0 := by
  have hC_nonneg : 0 ≤ C := by
    by_contra hCneg
    have hCneg' : C < 0 := lt_of_not_ge hCneg
    let y : ComplexSpace 3 := Pi.single 0 ((ε / 2 : ℝ) : ℂ)
    have h0 : ‖y 0‖ < ε := by
      simp [y]
      rw [abs_of_pos hε]
      linarith
    have h1 : ‖y 1‖ < ε := by simpa [y] using hε
    have h2 : ‖y 2‖ < ε := by simpa [y] using hε
    have hpow : 0 < (ε / 2 : ℝ) ^ (K + 1) := by positivity
    have hmax : max ‖y 0‖ ‖y 1‖ = ε / 2 := by
      simp [y, abs_of_pos hε, max_eq_left (show 0 ≤ ε / 2 by positivity)]
    have hfy : ‖f y‖ ≤ C * (ε / 2 : ℝ) ^ (K + 1) := by
      simpa [hmax] using hC y h0 h1 h2
    have hrhs : C * (ε / 2 : ℝ) ^ (K + 1) < 0 := mul_neg_of_neg_of_pos hCneg' hpow
    linarith [norm_nonneg (f y)]
  let q : ℕ := α 0 + α 1
  let N : ℕ := K + 1
  let n : ℕ := N - q
  have hqN : q ≤ N := by dsimp [q, N]; omega
  have hn : 0 < n := by dsimp [n, N, q]; omega
  let B : ℝ := max C 0 * ((ε / 2) ^ α 2)⁻¹
  have hB : 0 ≤ B := by
    dsimp [B]
    exact mul_nonneg (le_max_right _ _) (inv_nonneg.mpr (pow_nonneg (by positivity) _))
  have hcoefbound : ∀ t : ℝ, 0 < t → t < ε →
      ‖tripleCoefficient f α‖ ≤ B * t ^ n := by
    intro t ht htε
    let r : Fin 3 → ℝ := ![t, t, ε / 2]
    have hr : ∀ i, 0 < r i := by
      intro i
      fin_cases i <;> simp [r] <;> positivity
    have hcoords : ∀ y : ComplexSpace 3,
        (∀ i, ‖y i - (0 : ComplexSpace 3) i‖ ≤ r i) →
        (‖y 0‖ < ε ∧ ‖y 1‖ < ε ∧ ‖y 2‖ < ε) := by
      intro y hy
      have hy' : ∀ i, ‖y i‖ ≤ r i := by
        intro i
        simpa using hy i
      refine ⟨?_, ?_, ?_⟩
      · exact (hy' 0).trans_lt (by simpa [r] using htε)
      · exact (hy' 1).trans_lt (by simpa [r] using htε)
      · have hthird : ε / 2 < ε := by linarith
        exact (hy' 2).trans_lt (by simpa [r] using hthird)
    have hUbox : ∀ y : ComplexSpace 3,
        (∀ i, ‖y i - (0 : ComplexSpace 3) i‖ ≤ r i) → y ∈ U := by
      intro y hy
      rcases hcoords y hy with ⟨hy0, hy1, hy2⟩
      exact hU y hy0 hy1 hy2
    have hM : ∀ y : ComplexSpace 3,
        (∀ i, ‖y i - (0 : ComplexSpace 3) i‖ ≤ r i) →
        ‖f y‖ ≤ max C 0 * t ^ (K + 1) := by
      intro y hy
      have hy' : ∀ i, ‖y i‖ ≤ r i := by
        intro i
        simpa using hy i
      rcases hcoords y hy with ⟨hy0ε, hy1ε, hy2ε⟩
      have hy0 : ‖y 0‖ ≤ t := by simpa [r] using hy' 0
      have hy1 : ‖y 1‖ ≤ t := by simpa [r] using hy' 1
      have hmax : max ‖y 0‖ ‖y 1‖ ≤ t := max_le hy0 hy1
      have hpow : (max ‖y 0‖ ‖y 1‖) ^ (K + 1) ≤ t ^ (K + 1) :=
        pow_le_pow_left₀ (by positivity) hmax _
      calc
        ‖f y‖ ≤ C * (max ‖y 0‖ ‖y 1‖) ^ (K + 1) := hC y hy0ε hy1ε hy2ε
        _ ≤ C * t ^ (K + 1) := mul_le_mul_of_nonneg_left hpow hC_nonneg
        _ = max C 0 * t ^ (K + 1) := by rw [max_eq_left hC_nonneg]
    have hjet := Hilbert16.MixedLayers.norm_complexProfileJet_div_factorial_le
      (f := f) (U := U) hf (c := 0) (r := r) hr hUbox
      (M := max C 0 * t ^ (K + 1)) hM α
    have hprod : ∏ i : Fin 3, (r i)⁻¹ ^ α i =
        ((ε / 2) ^ α 2)⁻¹ * ((t ^ α 1)⁻¹ * (t ^ α 0)⁻¹) := by
      simp [r, Fin.prod_univ_succ]
      ring
    have hfirst : (t ^ α 1)⁻¹ * (t ^ α 0)⁻¹ = (t⁻¹) ^ q := by
      rw [← inv_pow, ← inv_pow, ← pow_add]
      simp [q, add_comm]
    have hcancel : t ^ N * (t⁻¹) ^ q = t ^ n := by
      rw [inv_pow]
      exact (pow_sub₀ t (ne_of_gt ht) hqN).symm
    calc
      ‖tripleCoefficient f α‖ ≤
          (max C 0 * t ^ (K + 1)) * ∏ i : Fin 3, (r i)⁻¹ ^ α i := by
        simpa [tripleCoefficient] using hjet
      _ = (max C 0 * ((ε / 2) ^ α 2)⁻¹) * (t ^ N * (t⁻¹) ^ q) := by
        rw [hprod, hfirst]
        ring
      _ = B * t ^ n := by rw [hcancel]
  have hnormzero : ‖tripleCoefficient f α‖ = 0 :=
    real_eq_zero_of_all_small_pow_bounds (norm_nonneg _) hB hε hn hcoefbound
  exact norm_eq_zero.mp hnormzero

end Hilbert16.OneRateLayers
