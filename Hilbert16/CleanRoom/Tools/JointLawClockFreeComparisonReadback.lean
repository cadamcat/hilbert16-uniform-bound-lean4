import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryRoomGrowthBound
/-! # Numerical comparisons of the same reference functions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P Q : FreePath F}

/-- A clock-free expression reads the reference functions and their
rates, regardless of the path's tuning anchor.
Source: 02-flags.tex:288–305,316–321; 03-separation.tex:91–112. -/
theorem RateExpression.eval_eq_of_clockFree (e : RateExpression m) (clockFree : e.ClockFree)
    (same : P.referenceLog = Q.referenceLog) (u : ℝ) :
    e.eval P u = e.eval Q u := by
  induction e <;> simp_all only [RateExpression.ClockFree, RateExpression.eval, FreePath.scale, FreePath.rate]

theorem RateThreshold.ready_iff_of_clockFree (H : RateThreshold m) (clockFree : H.ClockFree)
    (same : P.referenceLog = Q.referenceLog) (u : ℝ) :
    H.Ready P u ↔ H.Ready Q u := by
  constructor
  · intro ready e held
    rw [← e.1.eval_eq_of_clockFree (clockFree e held) same u]
    exact ready e held
  · intro ready e held
    rw [e.1.eval_eq_of_clockFree (clockFree e held) same u]
    exact ready e held

#print axioms RateExpression.eval_eq_of_clockFree
#print axioms RateThreshold.ready_iff_of_clockFree

end Hilbert16.Blueprint
