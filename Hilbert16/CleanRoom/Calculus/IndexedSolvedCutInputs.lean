import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.IndexedListedLaw
import Hilbert16.CleanRoom.Calculus.SolvedMembersOfGraph
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The selected frame and operands of an indexed cut

The pull of a selected old list uses its actual members and the frame of
that cut. The frame facts do not require a constant neighbourhood or a
larger side power for the cut's answers.
Source: `04-calculus.tex:197–241,623–652,1068–1105`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.Indexed

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Series

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {C : PacketCore Tag F (n + q) (Fin.append b u)} {V : ServedChart C}
  {near : ℕ → Set (ComplexSpace (n + q))} {order : ℕ}
  {raw : Fin v → RealPacketField Tag F (n + q) (Fin.append b u)}

/-- The selected member already has the frame of this cut. -/
theorem ListedOn.frameOf (listed : ListedOn V near order fun e => (raw e).core) (e : Fin v) :
    FrameOf C (raw e).core := by
  obtain ⟨_, Y, index, same, _, _⟩ := listed
  have core : (Y (index e)).core = (raw e).core := same e
  rw [← core]
  exact FrameOf.ofAtom _

/-- Each selected member contains the real room of this cut. -/
theorem ListedOn.realRoom_subset (listed : ListedOn V near order fun e => (raw e).core) (e : Fin v) :
    C.realDomain ⊆ (raw e).core.realDomain := by
  obtain ⟨_, Y, index, same, room, _⟩ := listed
  have core : (Y (index e)).core = (raw e).core := same e
  rw [← core]
  exact room (index e)

/-- Keep the actual selected atoms and their finite answers at the cut's own power. -/
theorem ListedOn.selectedLaw (listed : ListedOn V near order fun e => (raw e).core) :
    FiniteListLaw V near order fun e => (listed.frameOf e).atom := by
  have select (frames : ∀ e, FrameOf C (raw e).core) : FiniteListLaw V near order fun e => (frames e).atom := by
    obtain ⟨_, Y, index, same, _, law⟩ := listed
    have atoms : (fun e => (frames e).atom) = fun e => Y (index e) :=
      funext fun e => FrameAtom.eq_of_core (same e).symm
    rw [atoms]
    exact law.comap index
  exact select listed.frameOf

/-- When a common room is available for this cut, the fixed-room reader
can use it at the same selected power. -/
theorem ListedOn.withCommonService (listed : ListedOn V near order fun e => (raw e).core)
    {ordinary : Set (ComplexSpace (n + q))} (service : RoomService V ordinary) :
    JointGrowth.ListedOn V ordinary order fun e => (raw e).core := by
  obtain ⟨t, atoms, index, same, inside, law⟩ := listed
  exact ⟨t, atoms, index, same, inside, law.withCommonService service⟩

#print axioms ListedOn.frameOf
#print axioms ListedOn.realRoom_subset
#print axioms ListedOn.selectedLaw
#print axioms ListedOn.withCommonService

end Hilbert16.CleanRoom.JointGrowth.Indexed
