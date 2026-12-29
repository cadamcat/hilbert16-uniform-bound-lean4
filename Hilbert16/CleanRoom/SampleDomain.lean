import Hilbert16.Blueprint.PacketTests
import Hilbert16.CleanRoom.FlagSeeds
/-! # The open evaluation domain of a paid sample -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {T : PacketTest F n b R}

theorem Seed.domain_open (g : LiftedFunction Tag d) (input : ℂ → ComplexSpace d) (t : Tag) :
    IsOpen (domain g input t) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨r,tag,inside⟩
  filter_upwards [eventually_eventually_nhds.mpr inside] with y hy
  exact ⟨r,tag,hy⟩

namespace Refinement.Paid

variable {sign : Bool} {α : PacketLabel m} {z : ℂ} (h : Paid T sign α z)

end Refinement.Paid

end Hilbert16.CleanRoom
