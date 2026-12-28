import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextRequestSuccessor
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.HeldContextItems
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.JointRequestKeepsHeld
import Hilbert16.FramePolynomial.Pending.ContextNext
import Hilbert16.FramePolynomial.Pending.FrameOverlayLaterStep
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RetainedTransitions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Later polynomial histories on the context's paths

Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,101–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- A polynomial successor together with the actual context step that supplies
its seeds, path, lifts and retained collars.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,101–158. -/
structure FramePolyHistoryStep {C : PacketCore Tag F n b} {D : PacketData C}
    {A : PacketTuple C s} {p : PacketPolynomial s}
    {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    {g : PacketRequest m n k b → ℝ}
    (H : FramePolyHistory D A p prepare Q g) (R' : PacketRequest m n k b) where
  contextRequest : PacketRequest m n k b
  contextExtension : LaterRequestExtension (D.availability.state H.context).request contextRequest
  contextWords : HeldDemandsKept (D.availability.state H.context).request contextRequest
  history : FramePolyHistory D A p prepare Q g
  input : history.input = R'
  context : history.context = D.availability.next H.context contextRequest contextExtension contextWords
  requested : R'.Refines history.state.request
  compatible : LaterRequestExtension H.state.request history.state.request
  joins : history.state.request.retainedJoins = R'.retainedJoins
  collarWindow : R'.collarWindowConstant ≤ history.state.request.collarWindowConstant

/-- Advance a polynomial history through the context's actual next operation.
The prepared control request enters the union before the context state is
chosen; the polynomial evaluation is then built from that state's seeds.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,95–158.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def framePolyHistoryNext {C : PacketCore Tag F n b} (D : PacketData C)
    (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
      (D.availability.state h).request = (D.plan R₀).working)
    {β : Type} (Src : β → SeededFrameAtom C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
    (A : PacketTuple C s) (index : Fin s → ι) (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s)
    (Q : PacketRequest m n k b → PacketRequest m n k b) (g : PacketRequest m n k b → ℝ)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (hQjoin : ∀ R, (Q R).SameJoinControls R)
    (hQtransitions : ∀ X Y : PacketRequest m n k b,
      TransitionOrigins X.transitions Y.transitions (Q X).transitions (Q Y).transitions)
    (hWords : PreparationReadsWords (fun R => prepare (Q R)))
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (H : FramePolyHistory D A p prepare Q g) (R' : PacketRequest m n k b)
    (hext : LaterRequestExtension H.state.request R') (held : HeldDemandsKept H.state.request R')
    (selected : HeldDemandsKept (Q (framePolyControlPlan A p D H.input).working)
      (Q (framePolyControlPlan A p D R').working)) :
    FramePolyHistoryStep H R' := by
  classical
  apply Classical.choice
  let R := (framePolyControlPlan A p D R').working
  let B := framePolyBase prepare (Q R) R'
  have hRP : R.Refines (prepare (Q R)) :=
    ((polyTransitionClosure_refines A p R).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans
      ((hQ R).trans (refines (Q R)))
  have hRB : R'.Refines B :=
    (framePolyControlPlan A p D R').refines.trans
      (hRP.trans (framePolyBase_refines prepare (Q R) R'))
  have hjoin : B.retainedJoins = R'.retainedJoins :=
    (L.prepare_joinControls (Q R)).1.trans (hQjoin R).1
  have heps : ∀ j ∈ R'.retainedJoins,
      B.maximumJoinEpsilon j = R'.maximumJoinEpsilon j := by
    intro j hj
    exact ((L.prepare_joinControls (Q R)).2.1 j ((hQjoin R).1.symm ▸ hj)).trans
      (congrFun (hQjoin R).2.1 j)
  have hnorm : ∀ r ∈ B.normalizations, r ∉ R'.normalizations →
      ∀ j ∈ R'.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0 := by
    intro r hr hn j hj l hl
    apply (L.prepare_joinControls (Q R)).2.2.1 r hr ?_ j ?_ l hl
    · intro hrQ
      apply hn
      change r ∈ R.normalizations
      rw [← (hQjoin R).2.2]
      exact hrQ
    · exact (hQjoin R).1.symm ▸ hj
  let W₀ := (framePolyControlPlan A p D H.input).working
  have priorJoins : (D.availability.state H.context).request.retainedJoins =
      (prepare (Q W₀)).retainedJoins :=
    H.joins.trans ((L.prepare_joinControls (Q W₀)).1.trans (hQjoin W₀).1).symm
  have paidWords : WordsKept (prepare (Q W₀)) (prepare (Q R)) := by
    intro nonempty
    have oldJoins : H.state.request.retainedJoins.Nonempty := priorJoins.symm ▸ nonempty
    have sub : R.derivatives ⊆ W₀.derivatives := held.1 oldJoins
    exact hWords sub
  have sourceZeros : ListsFixedZeros C (Q W₀) :=
    (framePolyControlPlan_listsFixedZeros A p D H.input).mono
      (((polyTransitionClosure_refines A p W₀).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p W₀))).trans (hQ W₀))
  have paid : HeldPreparationItems (prepare (Q W₀)) B :=
    heldPreparationItems_congrLater (R := prepare (Q R)) rfl rfl rfl rfl
      (L.prepare_held sourceZeros selected)
  have nativeHeld : HeldDemandsKept (D.availability.state H.context).request B :=
    frameLibraryPreparation_heldInContext H.prepared priorJoins
      ⟨paidWords, paid.1, paid.2⟩
  obtain ⟨J, hJ, hJWords, hBnext, hjoins, hcollar⟩ :=
    framePolyContext_next_exists D H.context (framePolyControlPlan A p D H.input).working
      H.refines R' hext B hRB hjoin heps hnorm
      (framePolyBase_keepsJoinedTransitions (X := Q (framePolyControlPlan A p D H.input).working)
        (Y := Q R) (prepare := prepare) hext H.prepared
        (hQtransitions
          R (framePolyControlPlan A p D H.input).working)
        ((L.prepare_joinControls (Q (framePolyControlPlan A p D H.input).working)).2.2.2 (Q R))) held nativeHeld
  let H' := framePolyHistoryOfContext D hstates Src prepare refines W L
    A index hindex p Q g hQ hrule R' (D.availability.next H.context J hJ hJWords)
      ((framePolyBase_refines prepare (Q R) R').trans hBnext) hjoins
  refine ⟨{
    contextRequest := J
    contextExtension := hJ
    contextWords := hJWords
    history := H'
    input := rfl
    context := rfl
    requested := frameOverlay_refines_of (framePolyControlPlan A p D R').refines H'.refines
    compatible := ?_
    joins := hjoins
    collarWindow := hcollar }⟩
  exact frameOverlay_later_step hext (D.availability.compatible H.context J hJ hJWords)
    (framePolyControlPlan A p D R').refines rfl (fun _ ht _ => ht)

#print axioms framePolyHistoryNext

end Hilbert16.FramePolynomial
