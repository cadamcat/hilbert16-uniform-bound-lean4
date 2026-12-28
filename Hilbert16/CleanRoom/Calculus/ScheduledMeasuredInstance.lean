import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.UniformDatumLaw
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.LocalElimination.TestLaws
/-! # The retained lists of the chart induction

Use the measured list at the current stage of the calculation. Occurrence
selection keeps its enclosing list, and a product restriction or an
invertible affine substitution transports that whole list.
Source: `04-calculus.tex:95–127,184–241,623–673,1068–1137`. -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open JointGrowth.LaterWordsDraft

namespace MeasuredCalculation

scoped instance records : ScheduledRecords where
  retains := ScheduledMeasuredRecord
  complex h i := (ScheduledMeasuredRecord.uniform h i).law
  select h index := ScheduledMeasuredRecord.select h index
  recut_all h := ScheduledMeasuredRecord.recut_all h
  affine L h := ScheduledMeasuredRecord.affine L h

#print axioms records

end MeasuredCalculation

namespace JointGrowth.LaterWordsDraft

open scoped MeasuredCalculation
open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {members : Fin v → FrameAtom C} {X : Fin s → PacketCore Tag F n b}

theorem ScheduledPreparedRecorded.law (h : ScheduledPreparedRecorded C X) :
    ∃ (count : ℕ) (members : Fin count → FrameAtom C) (index : Fin s → Fin count),
      (∀ i, (members (index i)).core = X i) ∧ (∀ e, C.realDomain ⊆ (members e).core.realDomain) ∧
        ScheduledPreparedListedLaw C members :=
  ScheduledMeasuredRecord.law h

theorem ScheduledPreparedRecorded.of_law (room : ∀ e, C.realDomain ⊆ (members e).core.realDomain)
    (law : ScheduledPreparedListedLaw C members) (data : ∀ e, UniformDatumLaw (members e).core) :
    ScheduledPreparedRecorded C (fun e => (members e).core) :=
  ScheduledMeasuredRecord.of_law room law data

theorem ScheduledPreparedRecorded.served (h : ScheduledPreparedRecorded C X) :
    ∃ (V : ServedChart C) (near : ℕ → Set (ComplexSpace n)) (order : ℕ),
      ScheduledPreparedListedOn V near order X :=
  ScheduledMeasuredRecord.served h

#print axioms ScheduledPreparedRecorded.law
#print axioms ScheduledPreparedRecorded.of_law
#print axioms ScheduledPreparedRecorded.served

end JointGrowth.LaterWordsDraft
end Hilbert16.CleanRoom
