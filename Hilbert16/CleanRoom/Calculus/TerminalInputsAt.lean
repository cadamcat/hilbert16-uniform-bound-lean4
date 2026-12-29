import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Separation.Pending.UniformTerminalCutoff
import Hilbert16.CleanRoom.Calculus.ClockValues
import Hilbert16.CleanRoom.Calculus.TerminalBarrierTail
import Hilbert16.ZeroTargets.Pending.TerminalInputsBasic
/-! # Terminal source inputs of the late members at an explicit margin

The terminal source inputs of the late members of a uniform prefix family at the last band
(`exists_uniform_terminal_inputs`) with their left edges at an explicit margin past the working anchors. On a tail of
the members every forward shift is one unit past the working anchor plus the largest anchor-clock value of its
threshold (`eventually_ready_of_clockValuesAtMost`), the free-logarithm barrier holds from the working anchor
(`terminal_freeLog_barrier_tail`), and the reference logarithm triples after `c log 3` with `c` the rate constant of
the datum (`reference_backstep_of_selected`). With the growth, the source envelope and the far threshold of the coupling
given with bounds `vGrowth`, `vEnv`, `vFar` of their anchor-clock values and `wGrowth` of the backstep of the growth,
the margin is `terminalInputsMargin` of the backstep and the safe length of the request, these bounds and `c`.
Source: `03-separation.tex:91–112,435–500,1065–1147,1226–1238,1335–1374,1380–1392`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Separation
open scoped Topology

/-- The explicit margin of the terminal source inputs: the far shift, the bundle of the forward shifts, the barrier
shift and the backstep of the growth, the reference backstep `c log 3` and the safe length. -/
def terminalInputsMargin (back vFar vGrowth vEnv wGrowth rate safe : ℝ) : ℝ :=
  (back + 1 + max 0 vFar) + max (back + 1 + max 0 (max vGrowth (max vFar vEnv))) wGrowth + rate * Real.log 3 +
    |safe| + 2

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem packetTest_property_of_request_heq
    {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (hrequest : R₁ = R₂) (htest : HEq T₁ T₂)
    (Q : ∀ {R : PacketRequest m n k b}, PacketTest F n b R → Prop)
    (hQ : Q T₂) : Q T₁ := by
  cases hrequest
  have h := eq_of_heq htest
  cases h
  exact hQ

end Hilbert16.CleanRoom
