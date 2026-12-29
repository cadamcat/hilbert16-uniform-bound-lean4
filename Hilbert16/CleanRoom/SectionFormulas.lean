import Hilbert16.Blueprint.Pending.UniformBoundsStartRestriction
import Hilbert16.CleanRoom.SectionRequests
import Hilbert16.CleanRoom.SectionVisible
/-! # Finite formulas on the zero section

A formula built from constants and atoms by sums, products and exponentials reads the same atoms
on the restricted scalar. Its value on the section is the old value at the section point, and each
jet of its evaluation along a test is the old jet of the embedded word along the pushed test. The
transition remainders, the background transitions and the normalizations are such formulas.
Source: `04-calculus.tex:101–109,141–158,1089–1105`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OrdinaryProducers
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {C : PacketCore Tag F (n + 1) 0}

namespace SectionLaw

/-- The atom of the restricted scalar with the same constructor. -/
def liftAtom : PacketAtom C → PacketAtom (sectionCore C)
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

/-- The old atom with the same constructor. -/
def oldAtom : PacketAtom (sectionCore C) → PacketAtom C
  | .raw sign α => .raw sign α
  | .backgroundRaw l sign α => .backgroundRaw l sign α
  | .background sign j l => .background sign j l
  | .logarithm sign j l => .logarithm sign j l
  | .cutoff c => .cutoff c

@[simp] theorem oldAtom_liftAtom (a : PacketAtom C) : oldAtom (liftAtom a) = a := by
  cases a <;> rfl

@[simp] theorem liftAtom_oldAtom (a : PacketAtom (sectionCore C)) : liftAtom (oldAtom a) = a := by
  cases a <;> rfl

variable {W : PacketRequest m (n + 1) k (0 : Space (n + 1))}
  {reqs : List (Set (ComplexSpace n))} {T : PacketTest F n (0 : Space n) (sectionRequest W reqs)}

/-! ### The formulas of the bounds -/

end SectionLaw

end Hilbert16.CleanRoom
