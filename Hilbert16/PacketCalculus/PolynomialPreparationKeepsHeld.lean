import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolynomialOverlayEntries
import Hilbert16.PacketCalculus.PolynomialSourceEntries
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialHeld
import Hilbert16.PacketCalculus.SourceRequirements
/-! # The preparation of a polynomial keeps the held items

The transition closure and the source closure read finite lists, and every
operand prepares one common source request. When the earlier request lists the
fixed zero items, the prepared request pays each later item and entering prefix.
A constant polynomial has no operands and needs no listed zero.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The common source request at which the operands of a polynomial are
prepared: the source closure after the transition closure. -/
abbrev polyClosedSource (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  polyOrdinarySourceRequest A p (polyTransitionClosure A p R)

theorem polyClosedSource_refines (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : R.Refines (polyClosedSource A p R) :=
  (polyTransitionClosure_refines A p R).trans (polyOrdinarySourceRequest_refines A p _)

/-- The prepared polynomial request pays the later one when the common source
request does and each operand pays its own later preparation there. -/
theorem polyOrdinaryEvaluationMap_heldPreparation (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b}
    (source : HeldPreparationItems (polyClosedSource A.toPacketTuple p R) (polyClosedSource A.toPacketTuple p Q))
    (part : ∀ i, HeldPreparationItems
      ((A.evaluationMap i).prepare (polyClosedSource A.toPacketTuple p R))
      ((A.evaluationMap i).prepare (polyClosedSource A.toPacketTuple p Q))) :
    HeldPreparationItems ((polyOrdinaryEvaluationMap A p).prepare R)
      ((polyOrdinaryEvaluationMap A p).prepare Q) := by
  have joins (i : Fin s) : ((A.evaluationMap i).prepare (polyClosedSource A.toPacketTuple p R)).retainedJoins =
      (polyClosedSource A.toPacketTuple p R).retainedJoins :=
    ((A.evaluationMap i).controlsLoose _).retainedJoins
  exact ⟨joinPreparedRequests_heldItems source.1 joins (fun i => (part i).1),
    heldOwnedEntryPrefixes_iff.mp (joinPreparedRequests_ownedEntryPrefixes
      (heldOwnedEntryPrefixes_iff.mpr source.2) joins
      (fun i => heldOwnedEntryPrefixes_iff.mpr (part i).2))⟩

/-- The polynomial evaluation map keeps the held items and their entering
prefixes. The earlier request lists the fixed zero items, so a product can
split a zero prefix among its factors.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem polyOrdinaryEvaluationMap_keepsHeld (A : LooseSourceTuple C s) (p : PacketPolynomial s) :
    PreparationKeepsHeld C (polyOrdinaryEvaluationMap A p).prepare := by
  intro L R zeros kept
  have source := polyOrdinarySourceRequest_afterClosure_keepsHeld A.toPacketTuple p zeros kept
  have guard : HeldDemandsKept (polyClosedSource A.toPacketTuple p L) (polyClosedSource A.toPacketTuple p R) :=
    ⟨kept.words, source.1, source.2⟩
  exact polyOrdinaryEvaluationMap_heldPreparation A p source fun i =>
    (A.evaluationMap i).prepare_held (zeros.mono (polyClosedSource_refines A.toPacketTuple p L)) guard

/-- A constant polynomial has no operands and reads every prefix unchanged, so
its preparation needs no listed zero.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem constantPolynomial_heldPreparation (A : LooseSourceTuple C 0) (r : ℝ)
    {R Q : PacketRequest m n k b} (kept : HeldDemandsKept R Q) :
    HeldPreparationItems ((polyOrdinaryEvaluationMap A (.constant r)).prepare R)
      ((polyOrdinaryEvaluationMap A (.constant r)).prepare Q) := by
  have entries := polySourceRequest_entryPrefixes A.toPacketTuple (.constant r)
    (polyTransitionClosure_heldItemsCovered A.toPacketTuple (.constant r) kept.items)
    (polyTransitionClosure_entryPrefixes A.toPacketTuple (.constant r) kept.items
      (heldOwnedEntryPrefixes_iff.mpr kept.entries))
    (Or.inr fun _ _ _ _ asked => Finset.mem_singleton.mp asked)
  exact polyOrdinaryEvaluationMap_heldPreparation A (.constant r)
    ⟨polyOrdinarySourceRequest_afterClosure_heldItems A.toPacketTuple (.constant r) kept.items,
      heldOwnedEntryPrefixes_iff.mp entries⟩ (fun i => Fin.elim0 i)

#print axioms polyOrdinaryEvaluationMap_heldPreparation
#print axioms polyOrdinaryEvaluationMap_keepsHeld
#print axioms constantPolynomial_heldPreparation

end Hilbert16.PacketCalculus
