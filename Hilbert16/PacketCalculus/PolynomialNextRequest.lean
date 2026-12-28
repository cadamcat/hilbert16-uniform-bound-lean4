import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LaterWordJoinRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.PreparedNextHeld
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyMapShape
import Hilbert16.PacketCalculus.PolynomialPreparationKeepsHeld
import Hilbert16.PacketCalculus.PreparedEvaluation
/-! # Prepared requests of polynomial continuations

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

variable (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
  (p : PacketPolynomial s) (D : PacketData C)

/-- The source tuple of the inputs with their evaluation maps. -/
abbrev polySourceTuple : LooseSourceTuple C s := { A with evaluationMap := evalMap }

/-- The prepared request of a control demand: the polynomial evaluation preparation alone, with
no plan run. -/
abbrev polyDemandPrep (K : PacketRequest m n k b) : PacketRequest m n k b :=
  (polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare K

/-- The side weight by which a control demand is raised. -/
abbrev polyDemandRaise (K : PacketRequest m n k b) : ℝ :=
  polySideNeed (polySourceTuple A evalMap) p K
    (D.uniform_forward_anchors.growthBound (polyDemandPrep A evalMap p K))

/-- A control demand raised by its side weight. Only the side weight changes: no label, use,
transition or domain requirement is added and the room is kept. -/
abbrev polyDemand (K : PacketRequest m n k b) : PacketRequest m n k b :=
  K.raiseSideWeight (polyDemandRaise A evalMap p D K)

/-- The base request handed to `V.next`: the joined prepared later request, raised. The later
request is prepared directly; no plan is run at a later step. -/
def polyNextRequest (Q R' : PacketRequest m n k b) : PacketRequest m n k b :=
  (laterWordRequestJoin Q (polyDemandPrep A evalMap p R')).raiseSideWeight
    (polyDemandRaise A evalMap p D R')

theorem polyPrep_growthExtension_next (Q R' : PacketRequest m n k b) :
    (polyDemandPrep A evalMap p R').GrowthExtension (polyNextRequest (A := A) (evalMap := evalMap)
      (p := p) (D := D) Q R') :=
  ⟨(laterWordRequestJoin_refines_right Q _).trans
      (PacketRequest.growthExtension_raiseSideWeight _ _).refines,
    rfl, Finset.subset_union_right, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable {A evalMap p D}

/-- The polynomial transition and source closures leave the outer words alone;
only the operand maps can contribute more words. -/
theorem polyPrepareReadsWords (A : LooseSourceTuple C s) (p : PacketPolynomial s)
    (reads : ∀ i, PreparationReadsWords (A.evaluationMap i).prepare) :
    PreparationReadsWords (polyOrdinaryEvaluationMap A p).prepare := by
  intro R Q same
  let source (X : PacketRequest m n k b) := polyOrdinarySourceRequest A.toPacketTuple p (polyTransitionClosure A.toPacketTuple p X)
  have sourceSubset : (source R).derivatives ⊆ (source Q).derivatives := same
  change (source R).derivatives ∪ Finset.univ.biUnion
      (fun i => ((A.evaluationMap i).prepare (source R)).derivatives) ⊆
    (source Q).derivatives ∪ Finset.univ.biUnion
      (fun i => ((A.evaluationMap i).prepare (source Q)).derivatives)
  exact Finset.union_subset_union sourceSubset (Finset.biUnion_mono fun i _ => reads i sourceSubset)

/-- The native state pays the polynomial demand for the same outer words. -/
theorem polyNextRequest_wordsKept {A : PacketTuple C s}
    {evalMap : ∀ i, LooseEvaluationMap C (A.core i)} {p : PacketPolynomial s} {D : PacketData C}
    {Q R R' : PacketRequest m n k b}
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (refines : ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare
      (polyDemand A evalMap p D R)).Refines Q)
    (words : WordsKept ((polyDemand A evalMap p D R).overlay Q) R') :
    WordsKept Q (polyNextRequest (A := A) (evalMap := evalMap) (p := p) (D := D) Q R') := by
  intro held
  have subset : R'.derivatives ⊆ (polyDemand A evalMap p D R).derivatives := words held
  change Q.derivatives ∪ (polyDemandPrep A evalMap p R').derivatives ⊆ Q.derivatives
  exact Finset.union_subset Finset.Subset.rfl
    ((polyPrepareReadsWords (polySourceTuple A evalMap) p reads subset).trans refines.2.2.1)

/-- The next native request of a polynomial continuation keeps the whole
guard when the earlier preparation pays the later one. -/
theorem polyNextRequest_heldPreparation {A : PacketTuple C s}
    {evalMap : ∀ i, LooseEvaluationMap C (A.core i)} {p : PacketPolynomial s} {D : PacketData C}
    {Q R L : PacketRequest m n k b}
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (prepared : ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare
      (polyDemand A evalMap p D R)).Refines Q)
    (words : WordsKept ((polyDemand A evalMap p D R).overlay Q) L)
    (kept : HeldPreparationItems
      ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare ((polyDemand A evalMap p D R).overlay Q))
      ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare L)) :
    HeldDemandsKept Q (polyNextRequest A evalMap p D Q L) := by
  let M := polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p
  have shape := (polyOrdinaryMap_growthControlInvariant (polySourceTuple A evalMap) p
    (fun i X Y same => (evalMap i).growthControlInvariant X Y same)
    ((polyDemand A evalMap p D R).overlay Q) (polyDemand A evalMap p D R) ⟨rfl, rfl, rfl, rfl⟩).2
  have controls := M.controlsLoose ((polyDemand A evalMap p D R).overlay Q)
  have items := (preparedNext_held (prepare := M.prepare) prepared shape controls.retainedJoins.symm
    controls.normalizations.subset kept).raiseSideWeight (polyDemandRaise A evalMap p D L)
  exact ⟨polyNextRequest_wordsKept reads prepared words, items.1, items.2⟩

/-- The next native request of a polynomial continuation keeps the words, the
finite items and the entering prefixes at every held join.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:245–313. -/
theorem polyNextRequest_held {A : PacketTuple C s}
    {evalMap : ∀ i, LooseEvaluationMap C (A.core i)} {p : PacketPolynomial s} {D : PacketData C}
    {Q R L : PacketRequest m n k b}
    (reads : ∀ i, PreparationReadsWords (evalMap i).prepare)
    (prepared : ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) p).prepare
      (polyDemand A evalMap p D R)).Refines Q)
    (zeros : ListsFixedZeros C R)
    (held : HeldDemandsKept ((polyDemand A evalMap p D R).overlay Q) L) :
    HeldDemandsKept Q (polyNextRequest A evalMap p D Q L) :=
  polyNextRequest_heldPreparation reads prepared held.words
    (polyOrdinaryEvaluationMap_keepsHeld (polySourceTuple A evalMap) p ⟨zeros.1, zeros.2⟩ held)

/-- The prepared request at a constant polynomial's actual continuation
keeps the paid words, items, and entering prefixes. -/
theorem constantPolyNextRequest_held {A : PacketTuple C 0}
    {evalMap : ∀ i, LooseEvaluationMap C (A.core i)} {r : ℝ} {D : PacketData C}
    {Q R L : PacketRequest m n k b}
    (prepared : ((polyOrdinaryEvaluationMap (polySourceTuple A evalMap) (.constant r)).prepare
      (polyDemand A evalMap (.constant r) D R)).Refines Q)
    (held : HeldDemandsKept ((polyDemand A evalMap (.constant r) D R).overlay Q) L) :
    HeldDemandsKept Q (polyNextRequest A evalMap (.constant r) D Q L) :=
  polyNextRequest_heldPreparation (fun i => Fin.elim0 i) prepared held.words
    (constantPolynomial_heldPreparation (polySourceTuple A evalMap) r held)

#print axioms polyNextRequest_held
#print axioms constantPolyNextRequest_held

end Hilbert16.PacketCalculus
