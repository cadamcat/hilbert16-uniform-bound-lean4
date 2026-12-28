import Hilbert16.PackageProofs.FirstLeafProbeFamilies.Top.CollarUpper
/-!
# Finite earlier-child multipliers on a more vertical collar

Positive earlier precisions determine a collar ceiling before the later
geometry is chosen. The absolute collar comparison pays every finite
exponential multiplier with half of its original join precision.
Source: 03-separation.tex:1080–1090.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafProbeFamilies
open Set Hilbert16.Blueprint
open scoped BigOperators

/-- A finite set of positive decay precisions has one positive collar
ceiling, chosen using only exponents and these precisions. -/
theorem probe_finite_earlier_collar_ceiling (terms : Finset ℝ) (a : ℝ)
    (c : ℝ → ℝ) (hc : ∀ t ∈ terms, 0 < c t) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ terms, 4 * |a - t| * ε ≤ c t / 2 := by
  classical
  revert hc
  induction terms using Finset.induction_on with
  | empty => intro hc; exact ⟨1, zero_lt_one, by simp⟩
  | @insert t terms ht ih =>
    intro hc
    obtain ⟨ε, hε, hbudget⟩ := ih (fun s hs => hc s (Finset.mem_insert_of_mem hs))
    have hct := hc t (Finset.mem_insert_self _ _)
    let δ := c t / (8 * (1 + |a - t|))
    have hδ : 0 < δ := div_pos hct (by positivity)
    have hδpay : 4 * |a - t| * δ ≤ c t / 2 := by
      have hmul : δ * (8 * (1 + |a - t|)) = c t :=
        div_mul_cancel₀ _ (by positivity)
      have hnonneg := mul_nonneg (abs_nonneg (a - t)) hδ.le
      nlinarith
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact (mul_le_mul_of_nonneg_left (min_le_left δ ε) (by positivity)).trans hδpay
    · exact (mul_le_mul_of_nonneg_left (min_le_right δ ε) (by positivity)).trans (hbudget s hs)

/-- The universal collar upper bound absorbs one earlier child's finite
multiplier with half its decay, without a geometry constant in the ceiling. -/
theorem probe_earlier_multiplier_bound (a t ε K c J x : ℝ) (f Z : ℂ)
    (hgap : t < a) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hscale : x ≤ 4 * ε * J) (hre : Z.re = x)
    (hbudget : 4 * |a - t| * ε ≤ c / 2)
    (hbound : ‖f‖ ≤ K * Real.exp (-c * J)) :
    ‖Complex.exp (((a - t : ℝ) : ℂ) * Z) * f‖ ≤
      K * Real.exp (-(c / 2) * J) := by
  have hgap0 : 0 ≤ a - t := sub_nonneg.mpr hgap.le
  have hpaid : (a - t) * x ≤ (c / 2) * J := by
    rw [abs_of_nonneg hgap0] at hbudget
    have hmul := mul_le_mul_of_nonneg_left hscale hgap0
    have hbudget' := mul_le_mul_of_nonneg_right hbudget hJ
    nlinarith
  rw [norm_mul, Complex.norm_exp, Complex.re_ofReal_mul, hre]
  calc
    _ ≤ Real.exp ((a - t) * x) * (K * Real.exp (-c * J)) :=
      mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
    _ = K * Real.exp ((a - t) * x - c * J) := by
      rw [show (a - t) * x - c * J = (a - t) * x + (-c * J) by ring, Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith)) hK

/-- All finite earlier terms retain one half-precision exponential bound.
The finite cardinality is kept in the prefactor. -/
theorem probe_finite_earlier_multiplier_sum (terms : Finset ℝ) (a ε K c J x : ℝ)
    (f : ℝ → ℂ) (Z : ℂ) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hscale : x ≤ 4 * ε * J) (hre : Z.re = x)
    (hgaps : ∀ t ∈ terms, t < a)
    (hbudget : ∀ t ∈ terms, 4 * |a - t| * ε ≤ c / 2)
    (hbound : ∀ t ∈ terms, ‖f t‖ ≤ K * Real.exp (-c * J)) :
    ‖∑ t ∈ terms, Complex.exp (((a - t : ℝ) : ℂ) * Z) * f t‖ ≤
      (terms.card : ℝ) * K * Real.exp (-(c / 2) * J) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _t ∈ terms, K * Real.exp (-(c / 2) * J) :=
      Finset.sum_le_sum (fun t ht => probe_earlier_multiplier_bound a t ε K c J x
        (f t) Z (hgaps t ht) hK hJ hscale hre (hbudget t ht) (hbound t ht))
    _ = _ := by simp [mul_assoc]

end Hilbert16.PackageProofs.FirstLeafProbeFamilies
