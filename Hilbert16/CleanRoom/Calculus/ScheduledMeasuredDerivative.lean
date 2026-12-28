import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularRetainedListReserve
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.RecordedCalculation
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedSymbolMarks
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleControls
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledSweptList
import Hilbert16.CleanRoom.Calculus.ScheduledSweptOperations
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
/-! # Independent derivatives of a measured finite list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.PacketCalculus
open LaterWordsDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C}

/-- One step in either independent direction preserves the marked
windows, losing at most half the source precision and no join precision.
The derivative words are those of the actual retained operand map.
Source: `04-calculus.tex:95–109,291–313,356–432,504–534`. -/
theorem MeasuredSweptList.derivative (law : MeasuredSweptList V near order Y)
    (x : Fin v) (datum : ComplexDatumLaw (Y x).core) (slot : ComplexDerivativeSlot (n + k)) :
    MeasuredSweptList V near order (Fin.snoc Y (derivativeAtom (Y x) datum slot)) := by
  let leaves : DerivativeRule.Leaves (Y x) datum slot :=
    ⟨retainedDependent_listItemsRead (Y x).core datum.choose⟩
  have kept : DerivativeRule.KeptTail (Y x) datum slot := (Calculation.derivative_captured (Y x).core datum slot).1.kept
  have finite := law.finite.appendDerivative x datum slot kept leaves
    ⟨freeDomains (Y x).core datum.choose, restrictedDomains (Y x).core⟩
  rw [kept.atom] at finite ⊢
  exact law.appendOperand finite (DerivativeRule.operandMap leaves)
    (show (0 : ℝ) < 1 / 2 by norm_num)
    (DerivativeRule.retainedOperandMap_with_reserve (slot := slot) leaves.dependent (by norm_num) (by norm_num))

/-- The measured operation supplies the scheduled list and a uniform
datum for each member on the same product. -/
theorem MeasuredSweptList.formed (law : MeasuredSweptList V near order Y) :
    ScheduledPreparedFiniteListLaw V (fun _ => near) order Y ∧ MeasuredOn V Y ∧
      ∀ e, UniformDatumLaw (Y e).core := by
  obtain ⟨G, shape, answers, short, initial, later⟩ := law.selected
  let selected := SelectedPreparedList.ofUnreserved law.finite law.windows shape answers short
  exact ⟨selected.scheduledLaw (answers.announces_of_measuredClasses law.finite law.windows shape short initial later),
    ⟨⟨near, law.commonFrame⟩, G, shape, _, ⟨short.fits, short.orders, selected.short.reply⟩,
      answers.uniformFloors initial later⟩, answers.uniformMembers shape law.finite law.one law.regime law.frame⟩

#print axioms MeasuredSweptList.derivative
#print axioms MeasuredSweptList.formed

end Hilbert16.CleanRoom.JointGrowth
