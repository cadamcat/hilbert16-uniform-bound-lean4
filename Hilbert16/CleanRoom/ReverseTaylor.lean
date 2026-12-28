import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.FormulaSyntax
/-! # Evaluation of the finite reverse Taylor formulas -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PacketFormula

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k : ℕ} (f : PacketFormula d n m k) (w : Fin n)
  (base : Fin d → Space (n + k) → ℝ) (scale : Space (n + k) → Space m)

theorem eval_iterate_deriv (j : ℕ) :
    ((PacketFormula.deriv w)^[j] f).eval base scale =
      ambientJet (List.replicate j (Fin.castAdd k w)) (f.eval base scale) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', eval, ih, List.replicate_succ]
    rfl

/-- All the displayed jets are taken with the width still independent.
The value agrees with the finite polynomial at the very input at
which the corrected expression will be used.
Source: `05-elimination.tex:264–281`. -/
theorem eval_reverseTaylor (J : ℕ) (x : Space (n + k)) :
    (f.reverseTaylor w J).eval base scale x =
      Hilbert16.Blueprint.Elimination.reverseTaylor (Fin.castAdd k w) J (f.eval base scale) x := by
  unfold Hilbert16.Blueprint.Elimination.reverseTaylor
  induction J with
  | zero => simp [reverseTaylor, eval]
  | succ J ih =>
    simp only [reverseTaylor, eval, eval_power, eval_iterate_deriv, ih, Finset.sum_range_succ]
    ring

variable {a : ℕ → Space (n + k)} {b : Space n}
  {inputs : Fin d → Space (n + k) → ℝ} {scales : Space (n + k) → Space m}

theorem admissible_pow (h : Admissible a b inputs scales f) (j : ℕ) :
    Admissible a b inputs scales (f.pow j) := by
  induction j with
  | zero => exact trivial
  | succ j ih => exact ⟨ih, h⟩

theorem admissible_iterate_deriv (h : Admissible a b inputs scales f) (j : ℕ) :
    Admissible a b inputs scales ((PacketFormula.deriv w)^[j] f) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih

/-- Increasing the depth introduces no new analytic argument test.
Source: `05-elimination.tex:264–281,451–462,575–580`. -/
theorem admissible_reverseTaylor (h : Admissible a b inputs scales f) (J : ℕ) :
    Admissible a b inputs scales (f.reverseTaylor w J) := by
  induction J with
  | zero => exact trivial
  | succ J ih =>
    exact ⟨ih, ⟨trivial, admissible_pow (.mul (.const (-1)) (.ordinary w))
      ⟨trivial,trivial⟩ J⟩, admissible_iterate_deriv f w h J⟩

#print axioms eval_reverseTaylor
#print axioms admissible_reverseTaylor

end Hilbert16.CleanRoom.PacketFormula
