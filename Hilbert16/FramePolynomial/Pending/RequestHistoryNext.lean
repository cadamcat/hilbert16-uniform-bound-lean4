import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextRequestSuccessor
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.HeldContextItems
import Hilbert16.FramePolynomial.JointRequestKeepsHeld
import Hilbert16.FramePolynomial.Pending.ContextNext
import Hilbert16.FramePolynomial.Pending.FrameOverlayLaterStep
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.SeededHistoryState
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.RetainedTransitions
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Later polynomial states at their requested endpoints

Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,101–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

private theorem packetTest_anchor_heq
    {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (e : R₁ = R₂) (h : HEq T₁ T₂) : T₁.workingAnchor = T₂.workingAnchor := by
  cases e
  cases eq_of_heq h
  rfl

private theorem packetTest_epsilon_heq
    {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (e : R₁ = R₂) (h : HEq T₁ T₂) (j : Fin m) :
    T₁.geometry.epsilon j = T₂.geometry.epsilon j := by
  cases e
  cases eq_of_heq h
  rfl

private theorem packetTest_roomStart_heq
    {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (e : R₁ = R₂) (h : HEq T₁ T₂) (sign : Bool) (j : Fin m) :
    (T₁.geometry.room sign j).start = (T₂.geometry.room sign j).start := by
  cases e
  cases eq_of_heq h
  rfl

private theorem packetTest_roomGood_heq
    {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (e : R₁ = R₂) (h : HEq T₁ T₂) (sign : Bool) (j : Fin m) (u : ℝ) :
    (T₁.geometry.room sign j).good u = (T₂.geometry.room sign j).good u := by
  cases e
  cases eq_of_heq h
  rfl

private theorem packetTest_roomCollar_heq
    {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (e : R₁ = R₂) (h : HEq T₁ T₂) (sign : Bool) (j : Fin m) (z : ℂ) :
    z ∈ (T₁.geometry.room sign j).collar ↔ z ∈ (T₂.geometry.room sign j).collar := by
  cases e
  cases eq_of_heq h
  rfl

private theorem packetTest_samePath_heq
    {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁) (h : SamePacketPath T₁ T₂)
    (e₃ : R₃ = R₂) (h₃ : HEq T₃ T₂) : SamePacketPath T₀ T₃ := by
  cases e₀
  cases e₃
  rw [eq_of_heq h₀, eq_of_heq h₃]
  exact h

/-- Polynomial bounds on the context family at one finite request. -/
@[reducible] private def framePolyRequestHistoryAt
    {C : PacketCore Tag F n b} (D : PacketData C)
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
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g)
    (R : PacketRequest m n k b) (zeros : ListsFixedZeros C R) (h : D.availability.History)
    (hPO : (prepare (Q R)).Refines (D.availability.state h).request)
    (hjoins : (D.availability.state h).request.retainedJoins = R.retainedJoins) :
    FramePolyRequestHistory D A p prepare Q g :=
  let seed := framePolySeededHistoryState_exists D hstates Src prepare refines W L
    A index hindex p Q g hQ hrule R h hPO
  let hRO := Classical.choose seed
  let packed := Classical.choose_spec seed
  let E := Classical.choose packed
  have hE := Classical.choose_spec packed
  { working := R
    zeros := zeros
    context := h
    prepared := hPO
    refines := hRO
    joins := hjoins
    state := {
      request := R.frameOverlay (D.availability.state h).request
      family := (D.availability.state h).family.weaken
        (PacketRequest.frameOverlay_refines_right hRO) rfl
      evaluation := E
      bounds := Classical.choice hE.1 }
    request := rfl
    tests := HEq.rfl
    lifts := funext fun sign => funext fun j => hE.2.1 () sign j
    growth := hE.2.2 }

/- Set B := framePolyBase prepare (Q R') R'. Derive R'.Refines B,
joins, epsilons and new-normalization vanishing from hQ/hQjoin and
L.prepare_joinControls. Apply framePolyContext_next_exists to H.working.
Build the new history at R' by framePolyRequestHistoryOfContext_exists.
Use frameOverlay_later_step with S'=R' and transport the actual source-next
path, anchor, lifts, joins and collars using both histories' tests/lifts. -/
/-- Advance through the actual context next, using the later request itself
as polynomial endpoint, with all source continuation comparisons retained.
Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,101–158.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
theorem framePolyRequestHistoryNext_exists {C : PacketCore Tag F n b} (D : PacketData C)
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
    (H : FramePolyRequestHistory D A p prepare Q g)
    (R' : PacketRequest m n k b) (hext : LaterRequestExtension H.state.request R')
    (held : HeldDemandsKept H.state.request R')
    (selected : HeldDemandsKept (Q H.working) (Q R')) :
    Nonempty (FramePolyRequestHistoryStep H R') := by
  let B := framePolyBase prepare (Q R') R'
  have hRB : R'.Refines B :=
    ((polyTransitionClosure_refines A p R').trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R'))).trans
      ((hQ R').trans ((refines (Q R')).trans (framePolyBase_refines prepare (Q R') R')))
  have hjoin : B.retainedJoins = R'.retainedJoins :=
    (L.prepare_joinControls (Q R')).1.trans (hQjoin R').1
  have heps : ∀ j ∈ R'.retainedJoins,
      B.maximumJoinEpsilon j = R'.maximumJoinEpsilon j := by
    intro j hj
    exact ((L.prepare_joinControls (Q R')).2.1 j ((hQjoin R').1.symm ▸ hj)).trans
      (congrFun (hQjoin R').2.1 j)
  have hnorm : ∀ r ∈ B.normalizations, r ∉ R'.normalizations →
      ∀ j ∈ R'.retainedJoins, ∀ l, l ≤ j → r.exponent l = 0 := by
    intro r hr hn j hj l hl
    exact (L.prepare_joinControls (Q R')).2.2.1 r hr
      (fun hrQ => hn ((hQjoin R').2.2 ▸ hrQ)) j ((hQjoin R').1.symm ▸ hj) l hl
  have hext' : LaterRequestExtension
      (H.working.frameOverlay (D.availability.state H.context).request) R' :=
    H.request ▸ hext
  have held' : HeldDemandsKept
      (H.working.frameOverlay (D.availability.state H.context).request) R' :=
    H.request ▸ held
  have priorJoins : (D.availability.state H.context).request.retainedJoins =
      (prepare (Q H.working)).retainedJoins :=
    H.joins.trans ((L.prepare_joinControls (Q H.working)).1.trans (hQjoin H.working).1).symm
  have paidWords : WordsKept (prepare (Q H.working)) (prepare (Q R')) := by
    intro nonempty
    have oldJoins : H.state.request.retainedJoins.Nonempty := by
      rw [H.request]
      change (D.availability.state H.context).request.retainedJoins.Nonempty
      exact priorJoins.symm ▸ nonempty
    have sub : R'.derivatives ⊆ H.working.derivatives := by
      simpa only [H.request, PacketRequest.frameOverlay, PacketRequest.overlay] using held.1 oldJoins
    exact hWords sub
  have sourceZeros : ListsFixedZeros C (Q H.working) :=
    H.zeros.mono (((polyTransitionClosure_refines A p H.working).trans
      (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p H.working))).trans (hQ H.working))
  have laterZeros : ListsFixedZeros C R' := by
    have overlaid : ListsFixedZeros C
        (H.working.frameOverlay (D.availability.state H.context).request) := ⟨H.zeros.1, H.zeros.2⟩
    exact overlaid.mono hext'.1
  have paid : HeldPreparationItems (prepare (Q H.working)) B :=
    heldPreparationItems_congrLater (R := prepare (Q R')) rfl rfl rfl rfl
      (L.prepare_held sourceZeros selected)
  have nativeHeld : HeldDemandsKept (D.availability.state H.context).request B :=
    frameLibraryPreparation_heldInContext H.prepared priorJoins
      ⟨paidWords, paid.1, paid.2⟩
  obtain ⟨J, hJ, hJWords, hBnext, hjoins, hcollar⟩ :=
    framePolyContext_next_exists D H.context H.working H.refines R' hext' B hRB hjoin heps hnorm
      (framePolyBase_keepsJoinedTransitions (X := Q H.working)
        (Y := Q R') (prepare := prepare) hext' H.prepared
        (hQtransitions
          R' H.working)
        ((L.prepare_joinControls (Q H.working)).2.2.2 (Q R'))) held' nativeHeld
  let hnext := D.availability.next H.context J hJ hJWords
  let H' := framePolyRequestHistoryAt D hstates Src prepare refines W L
    A index hindex p Q g hQ hrule R' laterZeros hnext
    ((framePolyBase_refines prepare (Q R') R').trans hBnext) hjoins
  let Sold := D.availability.state H.context
  let Snew := D.availability.state hnext
  have oldRoom (sign : Bool) (j : Fin m) :
      (((D.availability.state H.context).family.weaken
        (PacketRequest.frameOverlay_refines_right H.refines) rfl).test ()).geometry.room sign j =
        (Sold.family.test ()).geometry.room sign j :=
    (Sold.family.test ()).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right H.refines) rfl sign j
  have newRoom (sign : Bool) (j : Fin m) :
      (((D.availability.state H'.context).family.weaken
        (PacketRequest.frameOverlay_refines_right H'.refines) rfl).test ()).geometry.room sign j =
        (Snew.family.test ()).geometry.room sign j :=
    (Snew.family.test ()).weaken_room_of_backstep (PacketRequest.frameOverlay_refines_right H'.refines) rfl sign j
  refine ⟨{
    contextRequest := J
    contextExtension := hJ
    contextWords := hJWords
    history := H'
    working := rfl
    context := rfl
    requested := frameOverlay_refines_of (PacketRequest.refines_refl R') H'.refines
    compatible := by
      rw [H.request]
      exact frameOverlay_later_step hext' (D.availability.compatible H.context J hJ hJWords)
        (PacketRequest.refines_refl R') rfl (fun _ ht _ => ht)
    retained := hjoins
    same_path := by
      have hpath : SamePacketPath
          (((D.availability.state H.context).family.weaken
            (PacketRequest.frameOverlay_refines_right H.refines) rfl).test ())
          (((D.availability.state hnext).family.weaken
            (PacketRequest.frameOverlay_refines_right H'.refines) rfl).test ()) :=
        D.availability.same_path H.context J hJ hJWords
      exact packetTest_samePath_heq H.request H.tests hpath H'.request H'.tests
    anchor := by
      rw [packetTest_anchor_heq H.request H.tests, packetTest_anchor_heq H'.request H'.tests]
      exact D.availability.anchor H.context J hJ hJWords
    lifts := H'.lifts.trans ((D.availability.lifts H.context J hJ hJWords).trans H.lifts.symm)
    joins := by
      intro sign j hj
      have hj0 : j ∈ Sold.request.retainedJoins := by
        rw [H.request] at hj
        exact hj
      have hctx := D.availability.joins H.context J hJ hJWords sign j hj0
      refine ⟨?_, ?_⟩
      · exact (packetTest_epsilon_heq H'.request H'.tests j).trans
          (hctx.1.trans (packetTest_epsilon_heq H.request H.tests j).symm)
      · intro u hu' hu
        have hstart' : ((Snew.family.test ()).geometry.room sign j).start < u := by
          rw [packetTest_roomStart_heq H'.request H'.tests sign j, newRoom] at hu'
          exact hu'
        have hstart : ((Sold.family.test ()).geometry.room sign j).start < u := by
          rw [packetTest_roomStart_heq H.request H.tests sign j, oldRoom] at hu
          exact hu
        exact (packetTest_roomGood_heq H'.request H'.tests sign j u).trans
          ((hctx.2 u hstart' hstart).trans
            (packetTest_roomGood_heq H.request H.tests sign j u).symm)
    join_collars := by
      intro sign j hj hjm z hz hstart
      have hj0 : j ∈ Sold.request.retainedJoins := by
        rw [H.request] at hj
        exact hj
      have hz' := (packetTest_roomCollar_heq H'.request H'.tests sign j z).mp hz
      rw [newRoom] at hz'
      have hstart0 : ((Sold.family.test ()).geometry.room sign j).start < z.re := by
        rw [packetTest_roomStart_heq H.request H.tests sign j, oldRoom] at hstart
        exact hstart
      have hz0 := D.availability.join_collars H.context J hJ hJWords sign j hj0 hjm z hz' hstart0
      apply (packetTest_roomCollar_heq H.request H.tests sign j z).mpr
      rw [oldRoom]
      exact hz0
    collarWindow := hcollar }⟩

#print axioms framePolyRequestHistoryNext_exists

end Hilbert16.FramePolynomial
