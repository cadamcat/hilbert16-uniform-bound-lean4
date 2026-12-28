import Mathlib.Analysis.Complex.Trigonometric
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationJets
/-!
# The triangular jet-matching coefficients

The finite triangular system for the tanh basis is solved recursively. Its
solution matches every prescribed positive jet through the matched order,
with the value offset carried by the bump, and its size is bounded by the
positive jets and `c₀` times the value offset, uniformly in `0 < c₀ ≤ c`.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology Real Nat
open Hilbert16.Blueprint

variable {n : ℕ}

/-- Recursive solution of the triangular jet system. -/
def jetCoeff (c c₀ : ℝ) (jet : ℕ → Space n) (δ : Space n) : ℕ → Space n
  | a => if a = 0 then 0 else
      (iteratedDeriv a (basisR c c₀ a) 0)⁻¹ •
        (jet a - iteratedDeriv a (bumpR c₀) 0 • δ -
          ∑ i : Fin a, iteratedDeriv a (basisR c c₀ i) 0 • jetCoeff c c₀ jet δ i)
termination_by a => a
decreasing_by exact i.isLt

theorem jetCoeff_zero (c c₀ : ℝ) (jet : ℕ → Space n) (δ : Space n) :
    jetCoeff c c₀ jet δ 0 = 0 := by
  rw [jetCoeff]; simp

/-- The jet equations of the triangular solution. -/
theorem jetCoeff_spec {c : ℝ} (hc : 0 < c) (c₀ : ℝ) (jet : ℕ → Space n) (δ : Space n)
    {a M : ℕ} (ha : a ≠ 0) (haM : a ≤ M) :
    iteratedDeriv a (bumpR c₀) 0 • δ + ∑ i ∈ Finset.range (M + 1),
      iteratedDeriv a (basisR c c₀ i) 0 • jetCoeff c c₀ jet δ i = jet a := by
  have hdiag : iteratedDeriv a (basisR c c₀ a) 0 ≠ 0 := by
    rw [(iteratedDeriv_basisR_zero c c₀ a).2]; positivity
  have hsplit : ∑ i ∈ Finset.range (M + 1), iteratedDeriv a (basisR c c₀ i) 0 •
      jetCoeff c c₀ jet δ i = ∑ i : Fin a, iteratedDeriv a (basisR c c₀ i) 0 •
      jetCoeff c c₀ jet δ i + iteratedDeriv a (basisR c c₀ a) 0 • jetCoeff c c₀ jet δ a := by
    have h1 : Finset.range (M + 1) = Finset.range (a + 1) ∪ Finset.Ico (a + 1) (M + 1) := by
      ext i; simp; omega
    rw [h1, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro i hi hi'; simp at hi hi'; omega)]
    have h2 : ∑ i ∈ Finset.Ico (a + 1) (M + 1), iteratedDeriv a (basisR c c₀ i) 0 •
        jetCoeff c c₀ jet δ i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp at hi
      rw [(iteratedDeriv_basisR_zero c c₀ i).1 a (by omega), zero_smul]
    rw [h2, add_zero, Finset.sum_range_succ, Fin.sum_univ_eq_sum_range
      (fun i => iteratedDeriv a (basisR c c₀ i) 0 • jetCoeff c c₀ jet δ i)]
  rw [hsplit]
  conv_lhs => rw [jetCoeff]
  rw [if_neg ha, smul_smul, mul_inv_cancel₀ hdiag, one_smul]
  abel

/-- Jet sizes through a finite order, excluding the value. -/
def positiveJetSize (m : ℕ) (jet : ℕ → Space n) : ℝ :=
  ∑ a ∈ Finset.range (m + 1), if a = 0 then 0 else ‖jet a‖

theorem positiveJetSize_nonneg (m : ℕ) (jet : ℕ → Space n) : 0 ≤ positiveJetSize m jet :=
  Finset.sum_nonneg fun a _ => by split_ifs <;> positivity

theorem norm_jet_le_positiveJetSize {m a : ℕ} (jet : ℕ → Space n) (ha : a ≠ 0) (ham : a ≤ m) :
    ‖jet a‖ ≤ positiveJetSize m jet := by
  unfold positiveJetSize
  have := Finset.single_le_sum (f := fun a => if a = 0 then 0 else ‖jet a‖)
    (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le ham))
  simpa [ha] using this

/-- Bound constants for the derivatives of the bump and basis. -/
def bumpConst (k : ℕ) : ℝ := k ! * 2 * (8 / π) ^ k

def basisConst (W : ℝ) (k : ℕ) : ℝ := k ! * 2 / W ^ k

theorem bumpConst_nonneg (k : ℕ) : 0 ≤ bumpConst k := by unfold bumpConst; positivity

theorem basisConst_nonneg {W : ℝ} (hW : 0 < W) (k : ℕ) : 0 ≤ basisConst W k := by
  unfold basisConst; positivity

theorem abs_iteratedDeriv_bumpR_le' {c₀ W : ℝ} (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hW : 0 < W)
    (hcW : c₀ * W ≤ π / 8) {k : ℕ} (hk : k ≠ 0) (t : ℝ) :
    |iteratedDeriv k (bumpR c₀) t| ≤ bumpConst k * c₀ := by
  refine (abs_iteratedDeriv_bumpR_le hc₀ hW hcW k t).trans ?_
  unfold bumpConst
  rw [show 8 * c₀ / π = (8 / π) * c₀ by ring, mul_pow, ← mul_assoc]
  gcongr
  exact pow_le_of_le_one hc₀.le hc₀1 hk

/-- Uniform bounds for the triangular solution. -/
theorem jetCoeff_bound {c W : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hW : 0 < W) (hcW : c * W ≤ π / 8)
    (m : ℕ) : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ (c₀ : ℝ), 0 < c₀ → c₀ ≤ c →
      ∀ (jet : ℕ → Space n) (δ : Space n), a ≤ m →
        ‖jetCoeff c c₀ jet δ a‖ ≤ C * (c₀ * ‖δ‖ + positiveJetSize m jet) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
  rcases Nat.eq_zero_or_pos a with h0 | hpos
  · exact ⟨0, le_rfl, fun c₀ _ _ jet δ _ => by subst h0; simp [jetCoeff_zero]⟩
  choose C hC0 hC using ih
  set S := ∑ i : Fin a, C i i.isLt
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => hC0 i i.isLt
  refine ⟨(1 + bumpConst a + basisConst W a * S) / (a ! * c ^ a), by
    have := bumpConst_nonneg a; have := basisConst_nonneg hW a; positivity, ?_⟩
  intro c₀ hc₀ hc₀c jet δ ham
  have hc₀1 : c₀ ≤ 1 := hc₀c.trans hc1
  have hc₀W : c₀ * W ≤ π / 8 := le_trans (mul_le_mul_of_nonneg_right hc₀c hW.le) hcW
  set X := c₀ * ‖δ‖ + positiveJetSize m jet
  have hX : 0 ≤ X := by have := positiveJetSize_nonneg m jet; positivity
  have ha0 : a ≠ 0 := by omega
  rw [jetCoeff, if_neg ha0, norm_smul, (iteratedDeriv_basisR_zero c c₀ a).2, norm_inv,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [div_mul_eq_mul_div, inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc ‖jet a - iteratedDeriv a (bumpR c₀) 0 • δ - ∑ i : Fin a,
        iteratedDeriv a (basisR c c₀ i) 0 • jetCoeff c c₀ jet δ i‖
      ≤ ‖jet a‖ + ‖iteratedDeriv a (bumpR c₀) 0 • δ‖ + ∑ i : Fin a,
          ‖iteratedDeriv a (basisR c c₀ i) 0 • jetCoeff c c₀ jet δ i‖ := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _)) (norm_sum_le _ _))
    _ ≤ X + bumpConst a * X + ∑ i : Fin a, basisConst W a * (C i i.isLt * X) := by
        gcongr with i
        · exact (norm_jet_le_positiveJetSize jet ha0 ham).trans (by
            have : 0 ≤ c₀ * ‖δ‖ := by positivity
            linarith)
        · rw [norm_smul, Real.norm_eq_abs]
          calc |iteratedDeriv a (bumpR c₀) 0| * ‖δ‖ ≤ bumpConst a * c₀ * ‖δ‖ :=
                mul_le_mul_of_nonneg_right (abs_iteratedDeriv_bumpR_le' hc₀ hc₀1 hW hc₀W ha0 0)
                  (norm_nonneg _)
            _ ≤ bumpConst a * X := by
                rw [mul_assoc]
                gcongr
                · exact bumpConst_nonneg a
                · have := positiveJetSize_nonneg m jet; linarith
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (abs_iteratedDeriv_basisR_le hc₀.le hc₀c hW hcW i a 0)
            (hC i i.isLt c₀ hc₀ hc₀c jet δ (by omega)) (norm_nonneg _)
            (basisConst_nonneg hW a)
    _ = (1 + bumpConst a + basisConst W a * S) * X := by
        rw [← Finset.mul_sum, ← Finset.sum_mul]; ring

end Hilbert16.ImplicitRoots
