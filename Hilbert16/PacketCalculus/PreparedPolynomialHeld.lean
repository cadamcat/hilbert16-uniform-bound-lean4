import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Held items in a common polynomial preparation

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:95–127,245–313.
-/

set_option autoImplicit false

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- The common request keeps held items of the caller and each actual prepared
input. Each input has the caller's held join indices. -/
theorem joinPreparedRequests_heldItems {R Q : PacketRequest m n k b}
    {old new : Fin s → PacketRequest m n k b}
    (kept : HeldItemsCovered R Q) (joins : ∀ i, (old i).retainedJoins = R.retainedJoins)
    (part : ∀ i, HeldItemsCovered (old i) (new i)) :
    HeldItemsCovered (joinPreparedRequests R old) (joinPreparedRequests Q new) := by
  refine ⟨?_, ?_, kept.normalizations, ?_, ?_⟩
  · intro j joined x listed touches
    rcases Finset.mem_union.mp listed with listed | added
    · exact Finset.mem_union_left _ (kept.labels j joined x listed touches)
    · obtain ⟨i, _, listed⟩ := Finset.mem_biUnion.mp added
      have prior := (part i).labels j ((joins i) ▸ joined) x listed touches
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, prior⟩)
  · intro j joined u used touches
    rcases List.mem_append.mp used with used | added
    · exact List.mem_append_left _ (kept.uses j joined u used touches)
    · obtain ⟨i, _, used⟩ := List.mem_flatMap.mp added
      have prior := (part i).uses j ((joins i) ▸ joined) u used touches
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, prior⟩)
  · intro j joined t selected touches fresh
    rcases List.mem_append.mp selected with selected | added
    · exact Finset.mem_union_left _ (kept.transitions j joined t selected touches
        (fun prior => fresh (List.mem_append_left _ prior)))
    · obtain ⟨i, _, selected⟩ := List.mem_flatMap.mp added
      have prior := (part i).transitions j ((joins i) ▸ joined) t selected touches
        (fun prior => fresh (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨i, List.mem_finRange i, prior⟩)))
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, prior⟩)
  · intro j joined t selected earlier
    rcases List.mem_append.mp selected with selected | added
    · exact List.mem_append_left _ (kept.earlierTransitions j joined t selected earlier)
    · obtain ⟨i, _, selected⟩ := List.mem_flatMap.mp added
      have prior := (part i).earlierTransitions j ((joins i) ▸ joined) t selected earlier
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, prior⟩)

/-- At the selected pair of source requests, the operand receipts imply
the same receipt on their actual common evaluation request. -/
theorem commonSourcePreparation_heldItems (A : LooseSourceTuple C s)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q)
    (inputs : ∀ i, HeldItemsCovered ((A.evaluationMap i).prepare R) ((A.evaluationMap i).prepare Q)) :
    HeldItemsCovered (commonSourcePreparation A R).request (commonSourcePreparation A Q).request :=
  joinPreparedRequests_heldItems kept
    (fun i => ((A.evaluationMap i).controlsLoose R).retainedJoins) inputs

/-- Restricting the ordinary room after closing the actual polynomial
transitions preserves the paid finite source items. -/
theorem polyOrdinarySourceRequest_afterClosure_heldItems (A : PacketTuple C s)
    (p : PacketPolynomial s) {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q) :
    HeldItemsCovered (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p Q)) := by
  have paid := polySourceRequest_heldItemsCovered A p (polyTransitionClosure_heldItemsCovered A p kept)
  exact ⟨paid.labels, paid.uses, paid.normalizations, paid.transitions, paid.earlierTransitions⟩

/-- The polynomial map preserves the held items when its inputs preserve them
at the two actual source requests used by the map. -/
theorem polyOrdinaryEvaluationMap_heldItems (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    {R Q : PacketRequest m n k b} (kept : HeldItemsCovered R Q)
    (inputs : ∀ i,
      HeldItemsCovered
        ((A.evaluationMap i).prepare
          (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p R)))
        ((A.evaluationMap i).prepare
          (polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p Q)))) :
    HeldItemsCovered ((polyOrdinaryEvaluationMap A p).prepare R)
      ((polyOrdinaryEvaluationMap A p).prepare Q) :=
  commonSourcePreparation_heldItems A
    (polyOrdinarySourceRequest_afterClosure_heldItems A.toPacketTuple p kept) inputs

#print axioms joinPreparedRequests_heldItems
#print axioms commonSourcePreparation_heldItems
#print axioms polyOrdinaryEvaluationMap_heldItems

end Hilbert16.PacketCalculus
