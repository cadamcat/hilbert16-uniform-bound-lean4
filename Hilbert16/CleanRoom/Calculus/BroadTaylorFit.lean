import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.ComparisonGraph
/-! # Higher trial orders in the fixed broad comparison tube -/

noncomputable section

namespace Hilbert16.CleanRoom

open Finset Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem scalarTaylor_gap (f : ℝ → ℂ) (u v C : ℝ) {lo hi : ℕ}
    (low : 0 < lo) (ordered : lo ≤ hi) (unit : |v| ≤ 1) (nonneg : 0 ≤ C)
    (bound : ∀ a ∈ Ico lo hi, ‖realJet a f u‖ ≤ C) :
    ‖realTaylor (hi - 1) f u v - realTaylor (lo - 1) f u v‖ ≤ C * ↑(hi - lo) * |v| ^ lo := by
  have hiPos : 1 ≤ hi := low.trans_le ordered
  simp only [realTaylor, Nat.sub_add_cancel hiPos, Nat.sub_add_cancel low]
  have interval : (range hi).filter (lo ≤ ·) = Ico lo hi := by
    ext a
    simp [and_comm]
  rw [sum_range_sub_sum_range ordered, interval]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a ∈ Ico lo hi, C * |v| ^ lo := by
      apply sum_le_sum
      intro a ha
      rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have factorial : 1 ≤ (a.factorial : ℝ) := by
        exact_mod_cast (show 1 ≤ a.factorial from Nat.factorial_pos a)
      have power : |v| ^ a ≤ |v| ^ lo := pow_le_pow_of_le_one (abs_nonneg _) unit (mem_Ico.mp ha).1
      have first : |v| ^ a / (a.factorial : ℝ) ≤ |v| ^ lo :=
        (div_le_self (pow_nonneg (abs_nonneg _) _) factorial).trans power
      exact (mul_le_mul first (bound a ha) (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)).trans_eq (mul_comm _ _)
    _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.card_Ico]; ring

variable {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b}

/-- Every extra Taylor coefficient pays its own height power on the fixed unit window.
The estimate concerns the actual composite real branch. Source: `04-calculus.tex:825–858,927–939`. -/
theorem branchTaylor_gap (branch : Space (n + k) → Space q) (test : PacketTest F n b R)
    (z : ℂ) (C : ℝ) {lo hi : ℕ}
    (low : 0 < lo) (ordered : lo ≤ hi) (unit : |z.im| ≤ 1) (nonneg : 0 ≤ C)
    (bound : ∀ a ∈ Ico lo hi, ∀ j,
      ‖realJet a (fun u => (branch (packetRealSourcePath test u) j : ℂ)) z.re‖ ≤ C) :
    ‖branchTaylor branch test (hi - 1) z - branchTaylor branch test (lo - 1) z‖ ≤
      C * ↑(hi - lo) * |z.im| ^ lo := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  exact scalarTaylor_gap (fun u => (branch (packetRealSourcePath test u) j : ℂ))
    z.re z.im C low ordered unit nonneg (fun a ha => bound a ha j)

end Hilbert16.CleanRoom
