import Mathlib.Analysis.Calculus.ContDiff.Comp
import Hilbert16.Blueprint.PacketTests
import Hilbert16.OrdinaryProducers.SectionPullback
/-!
# Independent jets along the ordinary zero section

A derivative slot of the lower-dimensional room lands on the corresponding
old slot: ordinary coordinates keep their order, the inserted coordinate is
skipped, and free coordinates stay free. Because the section sends basis
vectors to basis vectors, each independent jet of a smooth function along
the section is the old jet of the embedded word.
-/

noncomputable section

namespace Hilbert16.OrdinaryProducers

open Hilbert16.Blueprint

variable {m n k : ℕ}

/-- Read a lower-dimensional coordinate in the ambient space.
Ordinary indices stay ordinary, in order, and free indices stay free. -/
def embedZeroSectionIndex (n k : ℕ) : Fin (n + k) → Fin ((n + 1) + k) :=
  fun j => Fin.addCases (fun i => Fin.castAdd k (Fin.castSucc i))
    (fun i => Fin.natAdd (n + 1) i) j

/-- The same reading on a real or imaginary derivative slot. -/
def embedZeroSectionSlot (n k : ℕ) :
    ComplexDerivativeSlot (n + k) → ComplexDerivativeSlot ((n + 1) + k) :=
  fun s => (embedZeroSectionIndex n k s.1, s.2)

theorem embedZeroSectionIndex_ordinary (n k : ℕ) (j : Fin n) :
    embedZeroSectionIndex n k (Fin.castAdd k j) = Fin.castAdd k (Fin.castSucc j) := by
  simp [embedZeroSectionIndex, Fin.addCases_left]

theorem embedZeroSectionIndex_free (n k : ℕ) (j : Fin k) :
    embedZeroSectionIndex n k (Fin.natAdd n j) = Fin.natAdd (n + 1) j := by
  simp [embedZeroSectionIndex, Fin.addCases_right]

end Hilbert16.OrdinaryProducers
