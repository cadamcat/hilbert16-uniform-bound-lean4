import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.WindowDegree
/-! # The common budget and derivative loss for a finite set of transitions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

open Classical in
def fullBudget (R : PacketRequest m n k b) : ℝ :=
  ∑ t ∈ R.transitions.toFinset, |t.budget|

open Classical in
theorem fullBudget_ge (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) : t.budget ≤ fullBudget R :=
  (le_abs_self _).trans (Finset.single_le_sum (f := fun t => |t.budget|)
    (fun _ _ => abs_nonneg _) (List.mem_toFinset.mpr ht))

theorem fullBudget_exp (R : PacketRequest m n k b)
    {t : TransitionRequest m} (ht : t ∈ R.transitions) {S : ℝ} (pos : 0 ≤ S) :
    Real.exp (-fullBudget R * S) ≤ Real.exp (-t.budget * S) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (fullBudget_ge R ht)) pos)

/-- Divide the fixed cutoff margin over the finitely many
letters before choosing any test.
Source: `04-calculus.tex:245–285,288–313,632–652`. -/
def letterLoss (p : ℕ) : ℝ := ((p : ℝ) + 1)⁻¹

theorem letterLoss_pos (p : ℕ) : 0 < letterLoss p := by
  unfold letterLoss
  positivity

theorem letterLoss_total (p : ℕ) : (p : ℝ) * letterLoss p ≤ 1 := by
  unfold letterLoss
  rw [← div_eq_mul_inv]
  exact (div_le_one (by positivity)).mpr (by linarith)

#print axioms fullBudget_exp
#print axioms letterLoss_total

end Hilbert16.CleanRoom.Calculation
