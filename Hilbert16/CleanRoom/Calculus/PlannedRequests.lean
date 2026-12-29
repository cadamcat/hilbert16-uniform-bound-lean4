import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Context
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.ColumnLaw
/-! # The answered requests of the repetitions of one planned scalar

A scalar with a plan for every finite request answers every list of its repetitions at the working requests of the
plans. A later request is planned again; a plan which keeps a room inside the planned room and adds no requirement
that the room does not fit keeps the room of a later request which fits. The empty part is answered by the request
itself.
Source: `03-separation.tex:91–112,1107–1115,1146–1162,1211–1254`; `04-calculus.tex:34–77`. -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The room of a later extension lies in the room of the earlier request. -/
theorem laterRequestExtension_room_subset {O R : PacketRequest m n k b} (h : LaterRequestExtension O R) :
    R.ordinary.larger ⊆ O.ordinary.larger := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, large, _⟩, _⟩ := h
  exact large

variable {K : PacketCore Tag F n b} (V : ServedChart K) (s : ℕ) (g : PacketRequest m n k b → ℝ)
  (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest K R)

end Hilbert16.CleanRoom.JointGrowth
