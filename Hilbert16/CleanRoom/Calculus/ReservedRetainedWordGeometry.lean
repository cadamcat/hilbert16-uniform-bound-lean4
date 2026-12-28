import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedRetainedSeam
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeChain
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeMarkReads
import Hilbert16.CleanRoom.Calculus.SelectedDerivativeWord
import Hilbert16.CleanRoom.Calculus.SelectedSharedPreparedList
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
/-! # Mark and coherence data on the literal retained answer list -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial
  Hilbert16.RetestCompatibility.DerivativePassive

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C}

/-- The prepared list of an actual retained word keeps the mark and
coherence receipts of each occurrence. New occurrences use the
canonical selected derivative packets.
Source: 04-calculus.tex:90–109,141–158,223–241,356–402. -/
theorem SelectedPreparedMember.retainedWord_marksAndCoherence
    (P : SelectedPreparedMember V C) (D : PacketData C) (hm : 0 < m) (order : ℕ)
    (background : ∀ l, TerminalMarksFree (C.backgroundAtlas l))
    (reads : ∀ i, ReadsAtMarks V.carrier V.mark (P.atoms i).core)
    (marks : ∀ i, TerminalMarksFree (P.atoms i).core.toPacketAtlas)
    (coherent : ∀ i (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (P.atoms i).core R),
      PacketCoherence (P.atoms i).core order plan) :
    ∀ w, let M := retainedPreparedMember hm D P w
      ∀ i, ReadsAtMarks V.carrier V.mark (M.atoms i).core ∧
        TerminalMarksFree (M.atoms i).core.toPacketAtlas ∧
        ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest (M.atoms i).core R,
          PacketCoherence (M.atoms i).core order plan := by
  let packets : SelectedDerivativePackets hm D :=
    ⟨fun w => (retainedWordPacket hm C D w).1, fun w => (retainedWordPacket hm C D w).2, rfl, fun _ _ => rfl⟩
  let good (Q : PacketCore Tag F n b) := ReadsAtMarks V.carrier V.mark Q ∧ TerminalMarksFree Q.toPacketAtlas ∧
    ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest Q R, PacketCoherence Q order plan
  have root : good C := P.core ▸
    (show good (P.atoms P.selected).core from ⟨reads P.selected, marks P.selected, coherent P.selected⟩)
  have computed (w : List (ComplexDerivativeSlot (n + k))) : good (packets.packet w) :=
    ⟨(packets.word w).readsAtMarks root.1, (packets.word w).terminalMarksFree root.2.1 background,
      (packets.word w).coherent order root.2.2⟩
  intro w
  induction w with
  | nil => exact fun i => ⟨reads i, marks i, coherent i⟩
  | cons slot w prior =>
    let M := retainedPreparedMember hm D P w
    let N := retainedPreparedMember hm D P (slot :: w)
    change ∀ i, good (N.atoms i).core
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have atCore : (N.atoms (Fin.last M.size)).core = packets.packet (slot :: w) := N.core
      exact atCore.symm ▸ computed (slot :: w)
    · change good (extendedList M.atoms
        (DerivativeRule.retainedStepAtom (M.atoms M.selected) (M.dataAtMember (packets.data w)) slot)
        (finSuccEquivLast j.castSucc)).core
      rw [finSuccEquivLast_castSucc]
      exact prior j

/-- A fitted datum at the final selected core leaves the retained
construction unchanged. For the empty word the fitted datum is the
root datum itself. -/
theorem SelectedDerivativeWord.exists_onFinalDatum
    {hm : 0 < m} {D : PacketData C} {w : List (ComplexDerivativeSlot (n + k))}
    {Q : PacketCore Tag F n b} {A : PacketData Q}
    (word : SelectedDerivativeWord hm D w Q A) (fitted : PacketData Q) :
    ∃ root : PacketData C, (w ≠ [] → root = D) ∧
      Nonempty (SelectedDerivativeWord hm root w Q fitted) := by
  cases word with
  | nil => exact ⟨fitted, fun h => (h rfl).elim, ⟨SelectedDerivativeWord.nil⟩⟩
  | cons previous slot _ => exact ⟨D, fun _ => rfl, ⟨previous.cons slot fitted⟩⟩

#print axioms SelectedPreparedMember.retainedWord_marksAndCoherence
#print axioms SelectedDerivativeWord.exists_onFinalDatum

end Hilbert16.CleanRoom.JointGrowth
