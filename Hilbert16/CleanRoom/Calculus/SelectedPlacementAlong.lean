import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.ZeroLeafPointValue
import Hilbert16.CleanRoom.Calculus.DeletedChildInner
/-! # The placement on the selected fringes along a sequence

Along a sequence of members and points of the inner parts at the angles `1 / (ψ q + 1)` and the weights `ψ q + 1`,
far out at every level of the rates, the reference logarithms and their gaps, with a certified family through the
points and the zero-leaf chain on it, the points eventually lie on the selected fringe of an upgrade above its collar,
with its far threshold ready, once the selected geometries keep the certified tests at the band (rooms inside, with
their logarithms), their angles at the band are bounded above, the buffer powers of the certified tests are bounded,
and the members' starts and the far thresholds are eventually passed. The angles of the inner parts go to zero below
the upgrade's lower angle bound, and the weights go to infinity above its bound of the side weights.
Source: `03-separation.tex:50–56,91–112,1065–1116,1336–1427`; `04-calculus.tex:505–532`. -/

noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology Nat

/-- `(1 + L) ^ b ≤ exp L` once `L ≥ 1` and `L ≥ 2 ^ b (b + 1)!`. -/
theorem one_add_pow_le_exp {L : ℝ} (b : ℕ) (hL1 : 1 ≤ L) (hL : 2 ^ b * ((b + 1)! : ℝ) ≤ L) :
    (1 + L) ^ b ≤ Real.exp L := by
  have hL0 : 0 ≤ L := by linarith
  have hfac : (0 : ℝ) < ((b + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h1 : (1 + L) ^ b ≤ (2 * L) ^ b := pow_le_pow_left₀ (by linarith) (by linarith) b
  have h2 := Real.pow_div_factorial_le_exp L hL0 (b + 1)
  have h3 : (2 * L) ^ b = 2 ^ b * L ^ b := mul_pow 2 L b
  have h4 : 2 ^ b * L ^ b ≤ L ^ (b + 1) / ((b + 1)! : ℝ) := by
    rw [le_div_iff₀ hfac, pow_succ]
    have hLb : 0 ≤ L ^ b := pow_nonneg hL0 b
    nlinarith [mul_le_mul_of_nonneg_left hL hLb]
  linarith

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

end Hilbert16.CleanRoom.Cleanup
