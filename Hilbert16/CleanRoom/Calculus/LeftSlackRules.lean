import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-! # The free rules on the real ray

At a real time past the start of a free path its free logarithms are real and equal to the reference logarithms of the
free nodes. The four global free rules then read as real identities: the last free node is the clock `e^u`; a chain node
lies a fixed multiple of `e^{u - a}` above the next node; a cap node lies above the next node by
`y (1 - e^{-x/y})` with `x = x₀ e^{u - a}` and `y = t e^{x_child}`; a tower node is an iterated exponential of the
logarithm of its terminal node plus `x₀ e^{u - a}`.
Source: `02-flags.tex:288–336,389–392`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- A free logarithm at a real time past the start is the real reference logarithm of its node. -/
theorem freeLog_ofReal (P : FreePath F) {u : ℝ} (hu : P.start < u) (i : Fin k) :
    P.freeLog u i = (P.referenceLog (F.freeNode i) u : ℂ) := by
  apply Complex.ext
  · rw [P.free_agreement i u hu, Complex.ofReal_re]
  · rw [P.freeLog_real u hu i, Complex.ofReal_im]

/-- The complex exponential of a real number is real. -/
theorem cexp_ofReal_sub (u a : ℝ) : Complex.exp ((u : ℂ) - (a : ℂ)) = (Real.exp (u - a) : ℂ) := by
  rw [← Complex.ofReal_sub, Complex.ofReal_exp]

/-- An iterated complex exponential of a real number is the iterated real exponential. -/
theorem cexp_iterate_ofReal (n : ℕ) (r : ℝ) : (Complex.exp^[n]) (r : ℂ) = ((Real.exp^[n] r : ℝ) : ℂ) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← Complex.ofReal_exp]
    exact ih _

variable (P : FreePath F) {u : ℝ} (hu : P.start < u)
include hu

/-- The last free node is the clock. -/
theorem last_real {l : Fin k} (rule : ∀ z : ℂ, P.freeLog z l = Complex.exp z) :
    P.referenceLog (F.freeNode l) u = Real.exp u := by
  rw [P.free_agreement l u hu, rule, ← Complex.ofReal_exp, Complex.ofReal_re]

/-- A chain node lies a fixed multiple of `e^{u - a}` above the next node. -/
theorem chain_real {l next : Fin k} {gap : ℝ}
    (rule : ∀ z : ℂ, P.freeLog z l = P.freeLog z next + (gap : ℂ) * Complex.exp (z - (P.anchor : ℂ))) :
    P.referenceLog (F.freeNode l) u = P.referenceLog (F.freeNode next) u + gap * Real.exp (u - P.anchor) := by
  rw [P.free_agreement l u hu, rule, freeLog_ofReal P hu next, cexp_ofReal_sub, ← Complex.ofReal_mul,
    ← Complex.ofReal_add, Complex.ofReal_re]

/-- A cap node lies above the next node by `y (1 - e^{-x/y})`. -/
theorem cap_real {l next child : Fin k} {x₀ t : ℝ}
    (rule : ∀ z : ℂ, P.freeLog z l = P.freeLog z next + ((t : ℂ) * Complex.exp (P.freeLog z child)) *
      (1 - Complex.exp (-(((x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))) /
        ((t : ℂ) * Complex.exp (P.freeLog z child)))))) :
    P.referenceLog (F.freeNode l) u = P.referenceLog (F.freeNode next) u +
      (t * Real.exp (P.referenceLog (F.freeNode child) u)) *
        (1 - Real.exp (-((x₀ * Real.exp (u - P.anchor)) / (t * Real.exp (P.referenceLog (F.freeNode child) u))))) := by
  rw [P.free_agreement l u hu, rule, freeLog_ofReal P hu next, freeLog_ofReal P hu child, cexp_ofReal_sub,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re]

/-- A tower node is an iterated exponential of its terminal node plus `x₀ e^{u - a}`. -/
theorem tower_real {l terminal : Fin k} {length : ℕ} {x₀ : ℝ}
    (rule : ∀ z : ℂ, P.freeLog z l =
      ((Complex.exp^[length - 1]) (Complex.exp (P.freeLog z terminal) ^ 2)) ^ 2 +
        (x₀ : ℂ) * Complex.exp (z - (P.anchor : ℂ))) :
    P.referenceLog (F.freeNode l) u =
      ((Real.exp^[length - 1]) (Real.exp (P.referenceLog (F.freeNode terminal) u) ^ 2)) ^ 2 +
        x₀ * Real.exp (u - P.anchor) := by
  rw [P.free_agreement l u hu, rule, freeLog_ofReal P hu terminal, cexp_ofReal_sub, ← Complex.ofReal_exp,
    ← Complex.ofReal_pow, cexp_iterate_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.ofReal_re]

#print axioms freeLog_ofReal
#print axioms cexp_iterate_ofReal
#print axioms last_real
#print axioms chain_real
#print axioms cap_real
#print axioms tower_real

end Hilbert16.CleanRoom.LeftSlack
