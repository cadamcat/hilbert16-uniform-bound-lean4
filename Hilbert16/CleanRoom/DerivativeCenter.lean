import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.CleanRoom.Factors
import Hilbert16.EliminationNumerics.LocalInverse
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.StructuralList
/-! # The derivative coordinate and its center polynomial -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n d : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

namespace PacketFormula

variable (f : PacketFormula d n m k) (z : Fin n) (p l : ℕ)

/-- Form all lower derivatives on the ambient chart. The
restriction to the derivative center is performed afterwards.
Source: `05-elimination.tex:710–743`. -/
def centerSum : ℕ → PacketFormula d n m k
  | 0 => .const 0
  | i + 1 => .add (centerSum i) (((deriv z)^[i] f).pow (2 * (l / (p - i))))

variable (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)
  (x : Space (n + k))

theorem eval_power (a : ℕ) :
    (f.pow a).eval base scale x = (f.eval base scale x) ^ a := by
  induction a with
  | zero => simp [pow, eval]
  | succ a ih => simp only [pow, eval, ih, pow_succ]

theorem eval_centerSum (q : ℕ) :
    (f.centerSum z p l q).eval base scale x =
      ∑ i ∈ Finset.range q, (((deriv z)^[i] f).eval base scale x) ^ (2 * (l / (p - i))) := by
  induction q with
  | zero => simp [centerSum, eval]
  | succ i ih => simp only [centerSum, eval, ih, eval_power, Finset.sum_range_succ]

theorem term_le_center (i : ℕ) (hi : i < p - 1) :
    |((deriv z)^[i] f).eval base scale x| ^ (2 * (l / (p - i))) ≤
      (f.centerSum z p l (p - 1)).eval base scale x := by
  rw [eval_centerSum, pow_mul, sq_abs, ← pow_mul]
  apply Finset.single_le_sum _ (Finset.mem_range.mpr hi)
  intro j _
  rw [pow_mul]
  exact pow_nonneg (sq_nonneg _) _

theorem degree_identity (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l)
    (i : ℕ) (hi : i < p - 1) : 2 * (l / (p - i)) * (p - i) = 2 * l := by
  rw [mul_assoc, Nat.div_mul_cancel (multiple _ (by omega) (by omega))]

end PacketFormula

namespace Endpoint

end Endpoint

end Hilbert16.CleanRoom
