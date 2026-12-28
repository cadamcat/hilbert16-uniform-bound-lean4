import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreciseMember
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.SelectedAnswerPrecision
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRateFamily
import Hilbert16.RequestRooms.AngularRooms
/-! # Read the selected precision over a member's frame

The atoms of a reframed list keep their own evaluations. Restricting
the chart to one member's frame preserves both numerical source rates.
Source: 03-separation.tex:91–112,142–147; 04-calculus.tex:223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C}
  {Y : Fin v → FrameAtom C} {growth : Fin v → PacketRequest m n k b → ℝ}

/-- The fixed source rates of a list stay fixed over the member frame. -/
theorem ListAnswers.preciseAt_toMember (answers : ListAnswers V Y growth)
    (P : FrameAtom C) (inside : P.core.realDomain ⊆ C.realDomain)
    (a : answers.Answer) (angles : Fin m → ℝ) (source join : Fin v → ℝ)
    (paid : answers.PreciseAt a angles source join) :
    (answers.toMember P inside).PreciseAt a angles source join := by
  intro u index on ι A angular carried fixed seed lifts δ hδ
  obtain ⟨J, preserves⟩ := paid index on ι A angular carried fixed seed lifts δ hδ
  exact ⟨J.toMember, preserves⟩

/-- Reframing a precise list keeps its selected core and its original answers. -/
def PreciseNativeMember.toMemberFrame (native : PreciseNativeMember V K)
    (P : FrameAtom C) (inside : P.core.realDomain ⊆ C.realDomain) :
    PreciseNativeMember (V.toMember P inside) K where
  size := native.size
  atoms e := (native.atoms e).toMember P
  selected := native.selected
  core := native.core
  growth := native.growth
  shapes := native.shapes
  answers := native.answers.toMember P inside
  precision a angles positive := by
    obtain ⟨source, join, both, precise⟩ := native.precision a angles positive
    exact ⟨source, join, both, native.answers.preciseAt_toMember P inside a angles source join precise⟩

#print axioms ListAnswers.preciseAt_toMember
#print axioms PreciseNativeMember.toMemberFrame

end Hilbert16.CleanRoom.JointGrowth
