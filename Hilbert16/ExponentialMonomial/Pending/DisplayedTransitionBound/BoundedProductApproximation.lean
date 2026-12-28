import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.Pending.DisplayedTransitionBound.SubJetSeriesBounds
import Hilbert16.ExponentialMonomial.SubJetBounds
/-! # Products of bounded approximations with a separate cutoff boundary -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- A common numerical constant for one product approximation step. -/
def productApproxJetConst (r : ℕ) (A B C : ℝ) : ℝ :=
  max 1 ((2 : ℝ) ^ r * A * B + ((2 : ℝ) ^ r * (2 * A * B) + C))

theorem productApproxJetConst_ge_one (r : ℕ) (A B C : ℝ) :
    1 ≤ productApproxJetConst r A B C := le_max_left _ _

/-- Bounded factors, their decaying errors, and one cutoff error give
bounded products and a product error at the same decay factor. -/
theorem subJetBound_product_approximation {q : ℕ} {f g a b c : ComplexSpace q → ℂ}
    {U : Set (ComplexSpace q)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a U) (hb : ContDiffOn ℝ (⊤ : ℕ∞) b U)
    (hc : ContDiffOn ℝ (⊤ : ℕ∞) c U) {x : ComplexSpace q} (hx : x ∈ U)
    {word : List (ComplexDerivativeSlot q)} {r : ℕ} (hr : word.length ≤ r)
    {A B C e : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hC : 0 ≤ C) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hF : SubJetBound f x word A ∧ SubJetBound a x word A ∧
      SubJetBound (fun y => f y - a y) x word (A * e))
    (hG : SubJetBound g x word B ∧ SubJetBound b x word B ∧
      SubJetBound (fun y => g y - b y) x word (B * e))
    (hboundary : SubJetBound (fun y => a y * b y - c y) x word (C * e)) :
    SubJetBound (fun y => f y * g y) x word (productApproxJetConst r A B C) ∧
    SubJetBound c x word (productApproxJetConst r A B C) ∧
    SubJetBound (fun y => f y * g y - c y) x word (productApproxJetConst r A B C * e) := by
  let V := (2 : ℝ) ^ r * A * B
  let E := (2 : ℝ) ^ r * (2 * A * B) + C
  have hA0 : 0 ≤ A := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpw : (2 : ℝ) ^ word.length ≤ (2 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr
  have hactual : SubJetBound (fun y => f y * g y) x word V :=
    (subJetBound_mul hU hf hg hx hF.1 hG.1).mono
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpw hA0) hB0)
  have hprod := subJetBound_product_error hU hf hg ha hb hx hG.1 hF.2.1 hF.2.2 hG.2.2
  have herr := subJetBound_add hU ((hf.mul hg).sub (ha.mul hb)) ((ha.mul hb).sub hc)
    hx hprod hboundary
  have hid : (fun y => (f y * g y - a y * b y) + (a y * b y - c y)) =
      fun y => f y * g y - c y := by funext y; ring
  rw [hid] at herr
  have herr' : SubJetBound (fun y => f y * g y - c y) x word (E * e) := by
    refine herr.mono ?_
    calc
      _ = ((2 : ℝ) ^ word.length * (2 * A * B) + C) * e := by ring
      _ ≤ E * e := by
        have hcoef := mul_le_mul_of_nonneg_right hpw (by positivity : 0 ≤ 2 * A * B)
        apply mul_le_mul_of_nonneg_right _ he
        dsimp [E]
        linarith
  have hformal := subJetBound_sub hU (hf.mul hg) ((hf.mul hg).sub hc) hx hactual herr'
  have hid' : (fun y => f y * g y - (f y * g y - c y)) = c := by funext y; ring
  rw [hid'] at hformal
  have hVD : V ≤ productApproxJetConst r A B C := by
    exact (by linarith : V ≤ V + E).trans (le_max_right _ _)
  have hED : E ≤ productApproxJetConst r A B C := by
    exact (by linarith : E ≤ V + E).trans (le_max_right _ _)
  have hformalD : V + E * e ≤ productApproxJetConst r A B C := by
    calc
      _ ≤ V + E := by linarith [mul_le_of_le_one_right hE he1]
      _ ≤ _ := le_max_right _ _
  exact ⟨hactual.mono hVD, hformal.mono hformalD,
    herr'.mono (mul_le_mul_of_nonneg_right hED he)⟩

end Hilbert16.ExponentialMonomial
