import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeGerms
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.DerivativeMember
import Hilbert16.CleanRoom.Calculus.MarkReads
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolGerms
import Hilbert16.CleanRoom.Calculus.RetainedSymbolMarks
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.ScheduledAppendChart
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledChartPaid
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeCuts
import Hilbert16.CleanRoom.Calculus.ScheduledMatchingClosure
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredDerivative
import Hilbert16.CleanRoom.Calculus.ScheduledOperandItems
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledUniformTransfers
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeTerms
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Independent differentiation on an order-dependent chart

The retained derivative has the same ordinary domain as its
operand. Its projected germ and terminal marks are those on the
given chart. The appended list uses the inherited supply and all
its original records at the fixed coherence order.
Source: `03-separation.tex:91–112,142–172,191–205`;
`04-calculus.tex:34–77,95–109,223–241,291–313,356–432,505–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.IndependentDerivatives
open Hilbert16.RetestCompatibility.DerivativePassive Hilbert16.PacketCalculus
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C}

set_option maxHeartbeats 4200000 in
theorem ScheduledSourcedChart.derivative (H : ScheduledSourcedChart V near order Y)
    (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (x : Fin v) (datum : ComplexDatumLaw (Y x).core) (slot : ComplexDerivativeSlot (n + k)) :
    Nonempty (ScheduledSourcedChart V near order (Fin.snoc Y (derivativeAtom (Y x) datum slot))) := by
  let dependent := retainedDependent_listItemsRead (Y x).core datum.choose
  let f := DerivativeRule.retainedOperandMap (slot := slot) dependent
  let operand := DerivativeRule.scheduledOperand (slot := slot) dependent
  let rule := operand.rule (V := V) H.growth (H.shape x)
  have kept : DerivativeRule.KeptTail (Y x) datum slot := (Calculation.derivative_captured (Y x).core datum slot).1.kept
  rw [kept.atom]
  have bg (l : Fin m) : TerminalMarksFree ((Y x).core.backgroundAtlas l) := by
    rw [(Y x).backgroundAtlas_frame]
    exact H.law.background_marks l
  have geo : ScheduledAtomOn V order (DerivativeRule.keptAtom (Y x) datum slot) :=
    ⟨Subset.antisymm (H.law.inside x) (H.covers x),
      DerivativeRule.keptAtom_marksFree (H.law.marks x)
        (fun q => retainedSymbols_marks (Y x).core datum.choose (freeDomains _ _) q slot bg (restrictedDomains _)),
      ReadsAtMarks.of_members H.law.reads.2
        (fun _ _ _ _ _ _ same => DerivativeRule.keptAtom_sameGerms_of_member (same x)),
      coherence_of_injective_lift _ (DerivativeRule.keptConstruction (Y x) datum slot).primitiveLift_injective,
      DerivativeRule.keptPruned (H.law.zero_pruned x)⟩
  have hm : 0 < m := (Nat.zero_le _).trans_lt C.firstBand.isLt
  have listed := derivativeListsChildDomains (retainedKept hm (Y x).core datum.choose slot)
  have items : f.PreparedItems := operands (Y x) datum.choose slot
  exact H.appendRule close operands geo (operand.growth_sameShape (H.shape x)) rule
    (DerivativeRule.scheduledOperand_transfersFloors (slot := slot) (H.shape x) dependent
      H.answers.toPreparedListAnswerData finSuccEquivLast)
    (f.heldMatching listed items (retainedKept_readsWords hm (Y x).core datum.choose slot) H.growth (H.shape x))

#print axioms ScheduledSourcedChart.derivative

end Hilbert16.CleanRoom.Route
