import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Availability
import Hilbert16.FramePolynomial.CommonFamily
import Hilbert16.FramePolynomial.CommonSelectedHistories
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.HistoryNext
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.FramePolynomial.Targets
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Availability with selected common polynomial states

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

private theorem selectedTest_of_heq {R₁ R₂ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    (request : R₁ = R₂) (tests : HEq T₁ T₂)
    (P : ∀ {R : PacketRequest m n k b}, PacketTest F n b R → Prop)
    (holds : P T₂) : P T₁ := by
  cases request
  cases eq_of_heq tests
  exact holds

/-- Keep each selected common-family state on its actual context history.
A later request uses one successor of that history and retains its actual
functions, lifts and collars. Each selected state keeps its own comparison
threshold; coverage of supplied anchors uses one common evaluation and bound.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def framePolySelectedAvailability {C : PacketCore Tag F n b} (D : PacketData C)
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
    (hPlanned : FramePlannedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    PacketAvailability (framePolyCore A p) (framePolyPlan A p D prepare refines Q hQ) := by
  let V := framePolyAvailability D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule
  let step (H : FramePolySelectedHistory D A p prepare Q g) (R' : PacketRequest m n k b)
      (hr : LaterRequestExtension H.state.request R') (held : HeldDemandsKept H.state.request R') :=
    framePolyHistoryNext D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hrule H.source R'
      (H.request ▸ hr) (H.request ▸ held) (hPlanned H.source R' (H.request ▸ hr) (H.request ▸ held))
  refine {
    History := FramePolySelectedHistory D A p prepare Q g
    state := FramePolySelectedHistory.state
    free_rules := fun H => H.state.family.free_rules ()
    next := fun H R' hr held => FramePolySelectedHistory.ofHistory (step H R' hr held).history
    requested := fun H R' hr held => (step H R' hr held).requested
    compatible := ?_
    initial_joins := V.initial_joins
    extension_joins := fun H R' hr held => (step H R' hr held).joins
    clock_expression := fun H => H.state.family.logarithm_comparisons _
    gap_expressions := fun H j l hjl => H.state.family.gap_comparisons j l hjl
    same_path := ?_
    anchor := ?_
    lifts := ?_
    joins := ?_
    join_collars := ?_
    collar_window := fun H R' hr held => (step H R' hr held).collarWindow
    through_anchors := ?_ }
  · intro H R' hr held
    change LaterRequestExtension H.state.request (step H R' hr held).history.state.request
    exact H.request.symm ▸ (step H R' hr held).compatible
  · intro H R' hr held
    exact selectedTest_of_heq H.request H.tests
      (fun {_} T => SamePacketPath T ((step H R' hr held).history.state.family.test ()))
      (V.same_path H.source R' (H.request ▸ hr) (H.request ▸ held))
  · intro H R' hr held
    exact selectedTest_of_heq H.request H.tests
      (fun {_} T => T.workingAnchor ≤ ((step H R' hr held).history.state.family.test ()).workingAnchor)
      (V.anchor H.source R' (H.request ▸ hr) (H.request ▸ held))
  · intro H R' hr held
    exact (V.lifts H.source R' (H.request ▸ hr) (H.request ▸ held)).trans H.lifts.symm
  · intro H R' hr held sign j hj
    have hj' : j ∈ H.source.state.request.retainedJoins := H.request ▸ hj
    let Tnext := (step H R' hr held).history.state.family.test ()
    exact selectedTest_of_heq H.request H.tests (fun {_} T =>
      Tnext.geometry.epsilon j = T.geometry.epsilon j ∧
        ∀ u, (Tnext.geometry.room sign j).start < u → (T.geometry.room sign j).start < u →
          (Tnext.geometry.room sign j).good u = (T.geometry.room sign j).good u)
      (V.joins H.source R' (H.request ▸ hr) (H.request ▸ held) sign j hj')
  · intro H R' hr held sign j hj hjm z hz
    have hj' : j ∈ H.source.state.request.retainedJoins := H.request ▸ hj
    exact selectedTest_of_heq H.request H.tests
      (fun {_} T => (T.geometry.room sign j).start < z.re → z ∈ (T.geometry.room sign j).collar)
      (V.join_collars H.source R' (H.request ▸ hr) (H.request ▸ held) sign j hj' hjm z hz)
  · intro K T
    let M : Fin 0 → Fin n → ℝ := Fin.elim0
    have hM : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ)) :=
      fun _ e => Fin.elim0 e
    let S := framePolyCommonSubspaceFamily D Src prepare refines W L
      A index hindex p Q g hQ hrule K T 0 M hM
    let I := (framePolyCommonTests D A p prepare refines Q hQ K T g M S).val
    let Hs := framePolyCommonSelectedHistories D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hrule K T M S
    refine ⟨I, Hs.val, fun q => ?_⟩
    rw [(Hs.property q).2.2]
    exact ⟨rfl, HEq.rfl, rfl⟩

#print axioms framePolySelectedAvailability

end Hilbert16.FramePolynomial
