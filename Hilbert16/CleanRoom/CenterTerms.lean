import Hilbert16.CleanRoom.ReverseTaylor
/-! # Bounds for the lower derivatives on a derivative center -/

noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n d k : ℕ} (f : PacketFormula d n m k) (z : Fin n)
  {p l : ℕ} {a : ℕ → Space (n + k)} {b : Space n}
  {inputs : Fin d → Space (n + k) → ℝ} {scales : Space (n + k) → Space m}

/-- Both the visible and negligible bounds follow by taking the
appropriate even root of the term bound. The common multiple
ensures the displayed root is nonzero.
Source: `05-elimination.tex:733–766,847–852,880–888`. -/
theorem derivative_le_of_center (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l)
    (pos : 0 < l) (i : ℕ) (hi : i < p - 1) (x : Space (n + k)) {s K : ℝ}
    (scale : 0 ≤ s) (constant : 1 ≤ K)
    (bound : (f.centerSum z p l (p - 1)).eval inputs scales x ≤ K * s ^ (2 * l)) :
    |ambientJet (List.replicate i (Fin.castAdd k z)) (f.eval inputs scales) x| ≤
      K * s ^ (p - i) := by
  let e := 2 * (l / (p - i))
  have degree : e * (p - i) = 2 * l := degree_identity p l multiple i hi
  have he : 0 < e := Nat.pos_of_ne_zero fun eq => by
    rw [eq, zero_mul] at degree
    omega
  have lower := (f.term_le_center z p l inputs scales x i hi).trans bound
  rw [← f.eval_iterate_deriv z inputs scales i]
  apply le_of_pow_le_pow_left₀ he.ne' (mul_nonneg (zero_le_one.trans constant)
    (pow_nonneg scale _))
  rw [mul_pow, ← pow_mul, Nat.mul_comm (p - i) e, degree]
  exact lower.trans (mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ constant (show 1 ≤ e from he)) (pow_nonneg scale _))

end Hilbert16.CleanRoom.PacketFormula
