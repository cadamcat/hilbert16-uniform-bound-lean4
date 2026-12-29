import Hilbert16.TerminalAnnuli.MixedDomain
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepIdentity
import Hilbert16.TerminalAnnuli.LitExpr
import Hilbert16.TerminalAnnuli.StepOp
/-!
# Substituted step iterations

For letter equations the previous state cannot stay a coordinate slot: the
transfer equation must evaluate to the room transfer on every domain point,
so the `N`-fold step composition is a single nested expression. Here the
previous state is itself an expression. `iterExpr k` is the `k`-th sample as
an expression in the room slots; its value is the passage sample for every
slot point, with no admission needed. Regularity at each level is the
unit-ball condition on the substituted scaled arguments, enforced by linear
pair margins. A big-box twin of the step admission puts actual passage
samples in the doubled box.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {S : MixedSpec} {D c : ℕ} {P : Fin c → PrimitiveCall D}

/-! ## Iterated transfer expressions -/

/-! ## Linear pair margins -/

/-- One minus an expression. -/
def negOne (T : TerminalExpression P) : TerminalExpression P :=
  .add (.constant 1) (.mul (.constant (-1)) T)

/-- One plus an expression. -/
def posOne (T : TerminalExpression P) : TerminalExpression P :=
  .add (.constant 1) T

theorem negOne_eval (T : TerminalExpression P) (z : Space D) :
    (negOne T).eval z = 1 + -1 * T.eval z := by
  simp only [negOne, TerminalExpression.eval]

theorem posOne_eval (T : TerminalExpression P) (z : Space D) :
    (posOne T).eval z = 1 + T.eval z := by
  simp only [posOne, TerminalExpression.eval]

/-- From a margin pair to an absolute value below one. -/
theorem abs_lt_one_of_pairs (t : ℝ) (h0 : 0 < 1 + -1 * t)
    (h1 : 0 < 1 + t) : |t| < 1 := by
  rw [abs_lt]
  constructor <;> linarith

/-! ## Big-box step admission -/

/-- Admitted step arguments with passage samples lie in the doubled box. -/
theorem stepPt_big (M : MixedRoom S) (B : StepBox S) (N : ℕ) (hN : 0 < N)
    (x : MixedPoint S) (hx : x ∈ M.domain) (k : ℕ) (hk : k < N) (z : ℝ)
    (hL : sLen S x < N * B.wL) (hW : M.maxSlope * sLen S x ≤ N * B.wW)
    (hE : M.amp ≤ B.wE) (hz : |z - S.stateCenter| < 2 * B.wZ)
    (hP : M.pSlack ≤ B.wP) :
    stepPt N x k z ∈ B.big := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx' := hx
  obtain ⟨hL0, hW0, hWs, hleft, hright, -, -, hEa, hHa, -, hη⟩ := hx'
  have hL0' : 0 < sLen S x := hL0
  have hW0' : 0 < sSl S x := hW0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sLen_stepPt, abs_of_pos (div_pos hL0' hNr), div_lt_iff₀ hNr]
    have h1 : sLen S x < N * B.wL := hL
    nlinarith [B.wL_pos, hNr, h1, mul_pos hNr B.wL_pos]
  · rw [sSl_stepPt, abs_of_pos (div_pos hW0' hNr), div_lt_iff₀ hNr]
    have h2 : sSl S x < N * B.wW := lt_of_lt_of_le hWs hW
    have hpos : (0 : ℝ) < N * B.wW := mul_pos hNr B.wW_pos
    linarith [h2, hpos]
  · have h1 : ‖sE S x‖ < B.wE := lt_of_lt_of_le hEa hE
    refine (pi_norm_lt_iff (show (0 : ℝ) < 2 * B.wE by
      linarith [B.wE_pos])).mpr fun j => ?_
    have hr : 0 < (S.left.intercept j : ℝ) * sLen S x +
        (S.left.slope j : ℝ) * sSl S x := mem_iInter.mp hleft j
    have hs : (0 : ℝ) ≤ k / N := by positivity
    calc ‖sE S (stepPt N x k z) j‖
        ≤ ‖sE S x‖ := by
          simp only [sE_stepPt]
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
          calc |sE S x j| * Real.exp _ ≤ |sE S x j| * 1 :=
                mul_le_mul_of_nonneg_left (exp_neg_le_one hr hs) (abs_nonneg _)
            _ = ‖sE S x j‖ := by rw [mul_one, Real.norm_eq_abs]
            _ ≤ ‖sE S x‖ := norm_le_pi_norm _ j
      _ < 2 * B.wE := by linarith [h1, B.wE_pos]
  · have h1 : ‖sH S x‖ < B.wE := lt_of_lt_of_le hHa hE
    refine (pi_norm_lt_iff (show (0 : ℝ) < 2 * B.wE by
      linarith [B.wE_pos])).mpr fun j => ?_
    have hr : 0 < (S.right.intercept j : ℝ) * sLen S x +
        (S.right.slope j : ℝ) * sSl S x := mem_iInter.mp hright j
    have hs : (0 : ℝ) ≤ 1 - (k + 1) / N := by
      rw [sub_nonneg, div_le_one hNr]
      exact_mod_cast hk
    calc ‖sH S (stepPt N x k z) j‖
        ≤ ‖sH S x‖ := by
          simp only [sH_stepPt]
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
          calc |sH S x j| * Real.exp _ ≤ |sH S x j| * 1 :=
                mul_le_mul_of_nonneg_left (exp_neg_le_one hr hs) (abs_nonneg _)
              _ = ‖sH S x j‖ := by rw [mul_one, Real.norm_eq_abs]
              _ ≤ ‖sH S x‖ := norm_le_pi_norm _ j
      _ < 2 * B.wE := by linarith [h1, B.wE_pos]
  · rw [sIn_stepPt]; exact hz
  · rw [sPar_stepPt]
    have h1 : ‖sPar S x - S.parameterCenter‖ < B.wP := lt_of_lt_of_le hη hP
    linarith [h1, B.wP_pos]

/-- Passage samples satisfy the doubled input bound from the room center. -/
theorem stepPt_sample_big (M : MixedRoom S) (B : StepBox S) (N : ℕ)
    (hN : 0 < N) (x : MixedPoint S) (hx : x ∈ M.domain) (k : ℕ) (hk : k < N)
    (hL : sLen S x < N * B.wL) (hW : M.maxSlope * sLen S x ≤ N * B.wW)
    (hE : M.amp ≤ B.wE) (hP : M.pSlack ≤ B.wP)
    (hζ : M.inRad + (S.stateRadius - M.inRad) / 4 ≤ 2 * B.wZ) :
    stepPt N x k (M.solution x ((k : ℝ) / (N : ℝ))) ∈ B.big := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmem : ((k : ℝ) / (N : ℝ)) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) hNr.le
    · rw [div_le_one hNr]
      exact_mod_cast Nat.le_of_lt hk
  have hs := M.solution_center x hx _ hmem
  have hz : |M.solution x ((k : ℝ) / (N : ℝ)) - S.stateCenter| < 2 * B.wZ :=
    lt_of_lt_of_le hs hζ
  exact stepPt_big M B N hN x hx k hk _ hL hW hE hz hP

end Hilbert16.TerminalAnnuli
