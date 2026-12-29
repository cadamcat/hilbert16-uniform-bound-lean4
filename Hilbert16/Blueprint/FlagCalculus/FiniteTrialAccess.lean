import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealSubrooms
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
/-!
# Finite raw child access at actual trial inputs

The old response retains a prescribed owning-fringe sample and its actual
independent inputs. Requested children have one outer determination, also
at the terminal level. These are evaluation data before a new root or a
common numerical coefficient room is constructed.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Retaining the actual free logarithms and ordinary test functions
retains every independent path input. -/
theorem PacketTest.SameInputs.input_eq {d : ℕ} {c : Space d}
    {R R' : PacketRequest m d k c} {T : PacketTest F d c R} {U : PacketTest F d c R'}
    (h : T.SameInputs U) (z : ℂ) : T.input z = U.input z := by
  rcases h with ⟨hf, _, _, _, _, ho⟩
  simp only [PacketTest.input, hf, ho]

end Hilbert16.Blueprint
