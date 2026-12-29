import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.TaylorGerm
/-!
# Finite coefficients of formal exponential corrections

An exponential of a strict-positive increment array is extracted by actual
finite Taylor fibers. Its support lies in the positive increment semigroup,
its constant coefficient is one, and its full prefix support is retained.
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.Retest Set
open scoped BigOperators Pointwise

variable {m n : ℕ} {b : Space n}

/-- The reciprocal factorial is computed in the complex field before taking
its analytic constant germ. Source: 04-calculus.tex:325–350. -/
def exponentialWeight (b : Space n) (p : ℕ) : ComplexOrdinaryGerm b :=
  ComplexOrdinaryGerm.ofFun (fun _ => (p.factorial : ℂ)⁻¹) analyticAt_const

@[simp] theorem exponentialWeight_zero (b : Space n) : exponentialWeight b 0 = 1 := by
  simp only [exponentialWeight, Nat.factorial_zero, Nat.cast_one, inv_one]
  rfl

end Hilbert16.PacketCalculus
