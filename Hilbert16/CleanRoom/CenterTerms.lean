import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.ReverseTaylor
/-! # Bounds for the lower derivatives on a derivative center -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n d k : ℕ} (f : PacketFormula d n m k) (z : Fin n)
  {p l : ℕ} {a : ℕ → Space (n + k)} {b : Space n}
  {inputs : Fin d → Space (n + k) → ℝ} {scales : Space (n + k) → Space m}

/-- Storing the center sum uses no new analytic evaluations.
All derivatives are still in the ambient independent coordinate.
Source: `05-elimination.tex:710–743`. -/
theorem admissible_centerSum (h : Admissible a b inputs scales f) (q : ℕ) :
    Admissible a b inputs scales (f.centerSum z p l q) := by
  induction q with
  | zero => exact trivial
  | succ i ih =>
    exact ⟨ih, admissible_pow _ (admissible_iterate_deriv f z h i) _⟩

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

/-- The factor on the right can itself be a prescribed power of
the floor, with no numerical loss in taking the root. -/
theorem derivative_le_of_coarse (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l)
    (pos : 0 < l) (i : ℕ) (hi : i < p - 1) (x : Space (n + k)) {r : ℝ}
    (hr : 0 ≤ r) (M : ℕ)
    (bound : (f.centerSum z p l (p - 1)).eval inputs scales x ≤ r ^ (M * (2 * l))) :
    |ambientJet (List.replicate i (Fin.castAdd k z)) (f.eval inputs scales) x| ≤
      r ^ (M * (p - i)) := by
  rw [pow_mul] at bound ⊢
  simpa only [one_mul] using f.derivative_le_of_center z multiple pos i hi x
    (pow_nonneg hr M) (le_refl (1 : ℝ)) (by rw [one_mul]; exact bound)

#print axioms derivative_le_of_center
#print axioms derivative_le_of_coarse

end Hilbert16.CleanRoom.PacketFormula
