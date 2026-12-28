import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.ListedLawRules
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.ListedLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.LocalElimination.TestLaws
/-! # The law of a list with the derivative of a member appended

The law of a list over a served chart with one ceiling of the angles passes to the list with the independent derivative of
a member in one slot appended: the same chart, neighbourhood, number of real jets, ceiling and regime serve the longer
list, and the frame stays among the members. The appended derivative is then exposed after a recut of the list to its rooms
by `listedBy_of_append_selected`.
Source: `03-separation.tex:78–205,1107–1115,1211–1254`; `04-calculus.tex:34–77,90–158,223–241,356–432`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The law of a list passes to the list with the derivative of a member in one slot appended, given the open leaves of
the derivative rule. -/
theorem ListedLaw.derivative {Y : Fin v → FrameAtom C} (h : ListedLaw C Y) (x : Fin v)
    (datum : Hilbert16.LocalElimination.ComplexDatumLaw (Y x).core) (slot : ComplexDerivativeSlot (n + k))
    (kept : DerivativeRule.KeptTail (Y x) datum slot) (leaves : DerivativeRule.Leaves (Y x) datum slot)
    (list : DerivativeRule.ListLeaves (Y x) datum slot) :
    ListedLaw C (Fin.snoc (α := fun _ => FrameAtom C) Y (derivativeAtom (Y x) datum slot)) := by
  obtain ⟨V, near, order, law, one, regime, c₀, core⟩ := h
  refine ⟨V, near, order, law.appendDerivative x datum slot kept leaves list, one, regime, Fin.castSucc c₀, ?_⟩
  rw [Fin.snoc_castSucc]
  exact core

#print axioms ListedLaw.derivative

end Hilbert16.CleanRoom.JointGrowth
