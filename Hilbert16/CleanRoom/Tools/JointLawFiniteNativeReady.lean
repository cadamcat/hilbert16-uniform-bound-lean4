import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
/-! # A common ready input for a finite set of native outputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Appending demands on already selected joins preserves the retained
join list of the base request.
Source: 03-separation.tex:91–112,142–172,191–205; 04-calculus.tex:34–77. -/
theorem appendFiniteDemand_retainedJoins {R : PacketRequest m n k b}
    (L : List (PacketRequest m n k b))
    (joins : ∀ Q ∈ L, Q.retainedJoins ⊆ R.retainedJoins) :
    (appendFiniteDemand R L).retainedJoins = R.retainedJoins := by
  induction L with
  | nil => rfl
  | cons Q rest ih =>
    change Q.retainedJoins ∪ (appendFiniteDemand R rest).retainedJoins = R.retainedJoins
    rw [ih (fun W h => joins W (List.mem_cons_of_mem _ h))]
    exact Finset.union_eq_right.mpr (joins Q List.mem_cons_self)

#print axioms appendFiniteDemand_retainedJoins
end Hilbert16.CleanRoom.JointGrowth
