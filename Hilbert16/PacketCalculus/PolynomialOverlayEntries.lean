import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.HeldEntryPrefixesJoin
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyMapShape
import Hilbert16.PacketCalculus.PolynomialSourceEntries
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Entering prefixes at a selected polynomial continuation

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The selected common operand room retains the entering prefixes of its
caller and of each actual operand preparation. -/
theorem joinPreparedRequests_ownedEntryPrefixes {R Q : PacketRequest m n k b}
    {old new : Fin s → PacketRequest m n k b}
    (kept : HeldOwnedEntryPrefixes R Q) (joins : ∀ i, (old i).retainedJoins = R.retainedJoins)
    (part : ∀ i, HeldOwnedEntryPrefixes (old i) (new i)) :
    HeldOwnedEntryPrefixes (joinPreparedRequests R old) (joinPreparedRequests Q new) := by
  intro j joined
  obtain ⟨labels, uses, transitions⟩ := kept j joined
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    rcases Finset.mem_union.mp asked with literal | generated
    · exact Finset.mem_union_left _ (labels l literal (fun old => fresh (Finset.mem_union_left _ old)) depth)
    · obtain ⟨i, _, listed⟩ := Finset.mem_biUnion.mp generated
      have prior := (part i j ((joins i).symm ▸ joined)).1 l listed
        (fun old => fresh (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, old⟩))) depth
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, prior⟩)
  · intro u used fresh owned later
    rcases List.mem_append.mp used with literal | generated
    · exact (uses u literal (fun old => fresh (List.mem_append_left _ old)) owned later).imp id
        (Finset.mem_union_left _)
    · obtain ⟨i, _, used⟩ := List.mem_flatMap.mp generated
      have prior := (part i j ((joins i).symm ▸ joined)).2.1 u used
        (fun old => fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, old⟩)))
        owned later
      exact prior.imp id (fun old => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, old⟩))
  · intro t asked fresh depth
    rcases List.mem_append.mp asked with literal | generated
    · exact Finset.mem_union_left _ (transitions t literal (fun old => fresh (List.mem_append_left _ old)) depth)
    · obtain ⟨i, _, asked⟩ := List.mem_flatMap.mp generated
      have prior := (part i j ((joins i).symm ▸ joined)).2.2 t asked
        (fun old => fresh (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, old⟩))) depth
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, prior⟩)

/-- Raising the old side weight and taking its numerical controls from the
native request preserves the paid label, use and transition lists. -/
theorem polynomialOverlay_ownedEntryPrefixes (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q L : PacketRequest m n k b}
    (prepared : ((polyOrdinaryEvaluationMap A p).prepare R).Refines Q)
    (entries : HeldOwnedEntryPrefixes ((polyOrdinaryEvaluationMap A p).prepare (R.overlay Q))
      ((polyOrdinaryEvaluationMap A p).prepare L)) :
    HeldOwnedEntryPrefixes Q (laterWordRequestJoin Q ((polyOrdinaryEvaluationMap A p).prepare L)) := by
  let M := polyOrdinaryEvaluationMap A p
  have same := (polyOrdinaryMap_growthControlInvariant A p
      (fun i X Y shape => (A.evaluationMap i).growthControlInvariant X Y shape)
      (R.overlay Q) R ⟨rfl, rfl, rfl, rfl⟩).2
  have joins : Q.retainedJoins = (M.prepare (R.overlay Q)).retainedJoins :=
    (M.controlsLoose (R.overlay Q)).retainedJoins.symm
  refine heldOwnedEntryPrefixes_laterWordRequestJoin_of_items
    (P := M.prepare (R.overlay Q)) (Q := Q) ?_ ?_ ?_ joins entries
  · rw [same.1]
    exact prepared.1
  · intro u used
    rw [same.2.1] at used
    exact prepared.2.2.2.1 u used
  · intro t asked
    rw [same.2.2.1] at asked
    exact prepared.2.2.2.2.2.2.1 t asked

/-- A constant polynomial has no operands. Its source prefixes are the
original prefixes and retain their entering labels. -/
theorem constantPolynomialOverlay_ownedEntryPrefixes (A : LooseSourceTuple C 0) (r : ℝ)
    {R Q L : PacketRequest m n k b}
    (prepared : ((polyOrdinaryEvaluationMap A (.constant r)).prepare R).Refines Q)
    (kept : HeldItemsCovered (R.overlay Q) L) (entries : HeldOwnedEntryPrefixes (R.overlay Q) L) :
    HeldOwnedEntryPrefixes Q (laterWordRequestJoin Q ((polyOrdinaryEvaluationMap A (.constant r)).prepare L)) := by
  apply polynomialOverlay_ownedEntryPrefixes A (.constant r) (R := R) (Q := Q) (L := L) prepared
  let p : PacketPolynomial 0 := .constant r
  let source (X : PacketRequest m n k b) :=
    polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p X)
  have closed := polyTransitionClosure_heldItemsCovered A.toPacketTuple p kept
  have closedEntries := polyTransitionClosure_entryPrefixes A.toPacketTuple p kept entries
  have sourceEntries : HeldOwnedEntryPrefixes (source (R.overlay Q)) (source L) :=
    polySourceRequest_entryPrefixes A.toPacketTuple p
      closed closedEntries (Or.inr (fun _ _ _ _ asked => Finset.mem_singleton.mp asked))
  exact joinPreparedRequests_ownedEntryPrefixes
    (old := fun i => (A.evaluationMap i).prepare (source (R.overlay Q)))
    (new := fun i => (A.evaluationMap i).prepare (source L))
    sourceEntries (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

#print axioms joinPreparedRequests_ownedEntryPrefixes
#print axioms polynomialOverlay_ownedEntryPrefixes
#print axioms constantPolynomialOverlay_ownedEntryPrefixes

end Hilbert16.PacketCalculus
