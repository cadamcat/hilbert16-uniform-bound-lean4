import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.FormulaSyntax
/-! # The named scalar operands of an instruction -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {d n m k D N M K : ℕ}

/-- Read indices before imposing any equation. A derivative of
a stored operand reads the same index as its argument.
Source: `05-elimination.tex:264–281,310–328`. -/
def PacketFormula.readsSlot (j : ℕ) : PacketFormula d n m k → Prop
  | .base i => i.val = j
  | .ordinary _ | .const _ | .monomial _ => False
  | .add f g | .mul f g => f.readsSlot j ∨ g.readsSlot j
  | .deriv _ f | .freeDeriv _ f => f.readsSlot j
  | .analytic _ _ _ fs => ∃ i, (fs i).readsSlot j

def Instruction.readsSlot (j : ℕ) : Instruction → Prop
  | .absorb f => f.readsSlot j
  | .solve _ _ idx => ∃ i, (idx i).val = j
  | _ => False

def Instruction.writesSlot : Instruction → Option ℕ
  | .absorb (count := d) _ => some d
  | _ => none

def Instruction.solves : Instruction → Prop
  | .solve .. => True
  | _ => False

/-- A raised formula reads only the names assigned to its old slots. -/
theorem PacketFormula.readsSlot_map (f : PacketFormula d n m k)
    (slot : Fin d → Fin D) (ordinary : Fin n → Fin N) (free : Fin k → Fin K)
    (exponent : Space m → Space M) (j : ℕ)
    (read : (f.map slot ordinary free exponent).readsSlot j) :
    ∃ i : Fin d, (slot i).val=j := by
  induction f with
  | base i => exact ⟨i,read⟩
  | ordinary | const | monomial => exact False.elim read
  | add f g hf hg | mul f g hf hg => exact read.elim hf hg
  | deriv i f ih | freeDeriv i f ih => exact ih read
  | analytic s G U fs ih =>
    obtain ⟨i,h⟩ := read
    exact ih i h

#print axioms PacketFormula.readsSlot_map

end Hilbert16.CleanRoom
