import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
/-! # Finite plans from chosen truncations

A working request with its truncations is a plan of every request which it pays.
Source: `03-separation.tex:91–98,132–147`; `04-calculus.tex:46–57,141–158,280–304`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {K : PacketCore Tag F n b}
  {R W : PacketRequest m n k b}

/-- The plan of a finite request at a working request which pays it, with the chosen truncations. It needs no
comparisons beyond the rate and gap inequalities which every controlled family has. -/
def WorkingCuts.plan (cuts : WorkingCuts K W) (paid : PaysFiniteRequest R W) : PlannedPacketRequest K R where
  working := W
  refines := paid.refines
  comparisons := []
  comparisons_clockFree := fun _ h => (List.not_mem_nil h).elim
  buffer_requests := paid.buffers
  safe_interval := paid.safe
  collar_window := paid.collar
  truncation := cuts.truncation
  truncation_terms := cuts.truncation_terms
  child_use := cuts.child_use
  backgroundTruncation := cuts.backgroundTruncation
  backgroundTruncation_terms := cuts.backgroundTruncation_terms
  background_child_use := cuts.background_child_use

#print axioms WorkingCuts.plan

end Hilbert16.CleanRoom.JointGrowth
