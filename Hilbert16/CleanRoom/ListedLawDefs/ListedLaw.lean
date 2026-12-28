import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
/-! # The law of a list as a record

The law of a list over a served chart whose rooms are served below one ceiling of the angles, with a regime of the frame
and the frame among the members (`ListedLaw`). It stands below the joint law (`Hilbert16.CleanRoom.JointLaw`); the
theorems about it stay in `Hilbert16.CleanRoom.Calculus.ListedLaw`.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,223–241,407–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The law of a list over a served chart whose rooms are served below one ceiling of the angles, with a regime of the
frame and the frame among the members. -/
def ListedLaw (C : PacketCore Tag F n b) (Y : Fin v → FrameAtom C) : Prop :=
  ∃ (V : ServedChart C) (near : Set (ComplexSpace n)) (order : ℕ), FiniteListLaw V near order Y ∧
    OneCeilingRooms V near ∧ Nonempty (PacketRegimeWitness C) ∧ ∃ c₀ : Fin v, (Y c₀).core = C

end Hilbert16.CleanRoom.JointGrowth
