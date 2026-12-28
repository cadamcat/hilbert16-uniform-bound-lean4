import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.JointLawFreeRecut
import Hilbert16.CleanRoom.Tools.JointLawGrowthRecut
/-! # Restricting every stored operand on a common product -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination

namespace JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {X : Fin s → PacketCore Tag F n b}
  {U : Set (Space n)} {V : Set (Space k)}

/-- Retain all the listed cores when shrinking their common product. -/
theorem Listed.recut_all (old : Listed C X) (context : Inside C U V)
    (inside : ∀ i, Inside (X i) U V) (regime : PacketRegimeWitness (recut C U V context)) :
    Listed (recut C U V context) (fun i => recut (X i) U V (inside i)) := by
  obtain ⟨t, Y, index, same, room, law⟩ := old
  have atMember (i) : Inside (Y i).core U V :=
    ⟨context.1, context.2.1, context.2.2.1, context.2.2.2.trans (room i)⟩
  exact ⟨t, _, index, fun i => recut_congr (same i) (atMember (index i)), fun _ => Set.Subset.rfl,
    jointLaw_recut_all context atMember regime law⟩

end JointGrowth

namespace Stage

variable {Tag : Type} {m n k d : ℕ} {F : FlagSignature m k} {b : Space n}
  {Y : Fin (d + 1) → RealPacketField Tag F n b}

/-- The selected anchors pay a single restriction of the entire retained library.
Source: `04-calculus.tex:223–241`, `05-elimination.tex:691–705`. -/
theorem RawReady.cuttable (ready : RawReady Y) (A : PacketRegimeWitness (Y 0).core)
    (U : Set (Space n)) (V : Set (Space k)) (room : Inside (Y 0).core U V)
    (points : ∀ a, A.point a ∈ productSet U V) : cuttable Y U V := by
  have inside (i) : Inside (Y i).core U V :=
    ⟨room.1, room.2.1, room.2.2.1, room.2.2.2.trans (ready.2.2.2 i).symm.subset⟩
  let regime : PacketRegimeWitness (recut (Y 0).core U V (inside 0)) :=
    ⟨A.point, points, A.ordinary_converges, A.flag, A.flag_saturated, A.flag_scale, A.flag_background⟩
  exact ⟨inside, ready.1.recut_all (inside 0) inside ⟨_, (points 0).2⟩ regime⟩

#print axioms RawReady.cuttable

end Stage
end Hilbert16.CleanRoom
