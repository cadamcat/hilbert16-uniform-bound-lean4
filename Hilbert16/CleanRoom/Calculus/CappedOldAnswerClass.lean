import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
/-! # Selecting the numerical controls of an old answer -/

noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (law : ListAnswers V L G)

/-- The selected member class fixes the numerical class of the
list, with the finite items replaced by those of the class model.
Source: `04-calculus.tex:34–77,223–241`.
-/
theorem _root_.Hilbert16.Blueprint.PacketRequest.SameBeforeCeiling.controlsWithClassItems
    {W : ListRequest m n k v b} {model : PacketRequest m n k b} {e : Fin v}
    (h : model.SameBeforeCeiling (W.member e)) : model.SameBeforeCeiling (W.controls.withItems model) :=
  ⟨rfl, h.retainedJoins, rfl, rfl, rfl, rfl, h.jetOrder, h.taylorOrder,
    h.angularBufferPowers, h.safeIntervalLength, h.collarWindowConstant, h.ordinary, rfl⟩

end Hilbert16.CleanRoom.JointGrowth
