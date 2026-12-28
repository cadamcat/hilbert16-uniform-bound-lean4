import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedRetainedSeam
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RetainedDependentListItems
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Calculus.ScheduledDerivativeCuts
import Hilbert16.CleanRoom.Calculus.ScheduledExtensionData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # The recorded cutoff data of the retained words

A selected scalar starts with all three list selectors. Each derivative
reads the actual operand answers, with their original working requests,
reserves and cuts. The choices used in the negative-label calculation
are given by its finite schedule.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,356–432,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.RetestCompatibility.DerivativePassive

open ReserveDraft

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C J K T : PacketCore Tag F n b} {V : ServedChart C} {hm : 0 < m} {D : PacketData C}

/-- A member of a prepared list on the original served chart. -/
structure ScheduledWordData (V : ServedChart C) (K : PacketCore Tag F n b) where
  size : ℕ
  atoms : Fin size → FrameAtom C
  selected : Fin size
  core : (atoms selected).core = K
  growth : Fin size → PacketRequest m n k b → ℝ
  shapes : ∀ e R Q, R.SameGrowthShape Q → growth e R = growth e Q
  answers : PreparedListAnswerData V atoms growth

namespace ScheduledWordData

/-- The selected occurrence is read with the literal short-window
answers and the announcement for each finite class. -/
def Selected (M : ScheduledWordData V K) : Prop :=
  ∃ S : ScheduledPreparedListAnswers V M.atoms M.growth,
    S.toPreparedListAnswerData = M.answers ∧ M.answers.ShortWindows ∧ S.AnnouncesControls

/-- Data for the selected core, read at that actual member of the list. -/
def dataAtMember (P : ScheduledWordData V K) (D : PacketData K) : PacketData (P.atoms P.selected).core :=
  P.core.symm ▸ D

/-- Reading the data at the member leaves the selected derivative core unchanged. -/
theorem retainedStep_core (P : ScheduledWordData V K) (D : PacketData K) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) :
    (DerivativeRule.retainedStepAtom (P.atoms P.selected) (P.dataAtMember D) slot).core =
      (retainedKept hm K D slot).core := by
  cases P with
  | mk size atoms selected same growth shapes answers =>
    cases same
    rfl

/-- Append the retained derivative on the original answered frame. -/
def appendRetained (P : ScheduledWordData V K) (D : PacketData K) (hm : 0 < m)
    (slot : ComplexDerivativeSlot (n + k)) :
    ScheduledWordData V (retainedKept hm K D slot).core := by
  have dependent := retainedDependent_listItemsRead (P.atoms P.selected).core (P.dataAtMember D)
  let operand := DerivativeRule.scheduledOperand (slot := slot) dependent
  let rule := operand.rule (V := V) P.growth (P.shapes P.selected)
  let Z := DerivativeRule.retainedStepAtom (P.atoms P.selected) (P.dataAtMember D) slot
  let placement : Fin (P.size + 1) ≃ Option (Fin P.size) := finSuccEquivLast
  refine {
    size := P.size + 1
    atoms := fun e => extendedList P.atoms Z (placement e)
    selected := Fin.last P.size
    core := ?_
    growth := fun e => extendedGrowth P.growth (operand.growth (P.growth P.selected)) (placement e)
    shapes := ?_
    answers := rule.extendScheduledData P.answers placement }
  · change (extendedList P.atoms Z (finSuccEquivLast (Fin.last P.size))).core = _
    simp only [finSuccEquivLast_last, extendedList]
    exact P.retainedStep_core D hm slot
  · intro e R Q same
    rcases placement e with _ | e'
    · exact operand.growth_sameShape (P.shapes P.selected) R Q same
    · exact P.shapes e' R Q same

end ScheduledWordData

/-- The actual prepared list of each retained word on the original frame. -/
def scheduledWordData {Frame : PacketCore Tag F n b} {V : ServedChart Frame}
    (hm : 0 < m) (D : PacketData C) (root : ScheduledWordData V C) :
    ∀ word : List (ComplexDerivativeSlot (n + k)), ScheduledWordData V (retainedWordPacket hm C D word).1
  | [] => root
  | slot :: word =>
    (scheduledWordData hm D root word).appendRetained (retainedWordPacket hm C D word).2 hm slot

#print axioms ScheduledWordData.appendRetained
#print axioms scheduledWordData

end Hilbert16.CleanRoom.JointGrowth
