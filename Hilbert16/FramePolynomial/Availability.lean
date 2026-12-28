import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CommonFamily
import Hilbert16.FramePolynomial.CommonHistories
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.HistoryNext
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.FramePolynomial.Targets
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Availability of polynomial histories on a common frame

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The original polynomial plan has histories on the context's actual paths.
Each later step selects one context successor and retains that same choice
for its state, functions, lifts, joins and collars. Supplied targets are covered
by the common anchor construction with no ordinary subspace equations.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def framePolyAvailability {C : PacketCore Tag F n b} (D : PacketData C)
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
  let step (H : FramePolyHistory D A p prepare Q g) (R' : PacketRequest m n k b)
      (hr : LaterRequestExtension H.state.request R') (held : HeldDemandsKept H.state.request R') :=
    framePolyHistoryNext D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hrule H R' hr held
      (hPlanned H R' hr held)
  have rooms (H : FramePolyHistory D A p prepare Q g) (sign : Bool) (j : Fin m) :
      (H.state.family.test ()).geometry.room sign j =
        ((D.availability.state H.context).family.test ()).geometry.room sign j :=
    ((D.availability.state H.context).family.test ()).weaken_room_of_backstep
      (PacketRequest.frameOverlay_refines_right H.refines) rfl sign j
  refine {
    History := FramePolyHistory D A p prepare Q g
    state := FramePolyHistory.state
    free_rules := fun H => D.availability.free_rules H.context
    next := fun H R' hr held => (step H R' hr held).history
    requested := fun H R' hr held => (step H R' hr held).requested
    compatible := fun H R' hr held => (step H R' hr held).compatible
    initial_joins := ?_
    extension_joins := fun H R' hr held => (step H R' hr held).joins
    clock_expression := fun H => D.availability.clock_expression H.context
    gap_expressions := fun H j l hjl => D.availability.gap_expressions H.context j l hjl
    same_path := ?_
    anchor := ?_
    lifts := ?_
    joins := ?_
    join_collars := ?_
    collar_window := fun H R' hr held => (step H R' hr held).collarWindow
    through_anchors := ?_ }
  · intro K
    let R := (framePolyControlPlan A p D K).working
    let base := framePolyBase prepare (Q R) K
    exact (D.availability.initial_joins base).trans
      ((L.prepare_joinControls (Q R)).1.trans (hQjoin R).1)
  · intro H R' hr held
    change SamePacketPath ((D.availability.state H.context).family.test ())
      ((D.availability.state (step H R' hr held).history.context).family.test ())
    rw [(step H R' hr held).context]
    exact D.availability.same_path H.context _ (step H R' hr held).contextExtension (step H R' hr held).contextWords
  · intro H R' hr held
    change ((D.availability.state H.context).family.test ()).workingAnchor ≤
      ((D.availability.state (step H R' hr held).history.context).family.test ()).workingAnchor
    rw [(step H R' hr held).context]
    exact D.availability.anchor H.context _ (step H R' hr held).contextExtension (step H R' hr held).contextWords
  · intro H R' hr held
    have hnew : (((step H R' hr held).history.state).evaluation ()).lift =
        ((D.availability.state (step H R' hr held).history.context).evaluation ()).lift :=
      funext fun sign => funext fun j => (step H R' hr held).history.lifts () sign j
    have hctx : ((D.availability.state (step H R' hr held).history.context).evaluation ()).lift =
        ((D.availability.state H.context).evaluation ()).lift := by
      rw [(step H R' hr held).context]
      exact D.availability.lifts H.context _ (step H R' hr held).contextExtension (step H R' hr held).contextWords
    exact hnew.trans (hctx.trans
      (funext fun sign => funext fun j => (H.lifts () sign j).symm))
  · intro H R' hr held sign j hj
    change j ∈ (D.availability.state H.context).request.retainedJoins at hj
    rw [rooms, rooms]
    change
      ((D.availability.state (step H R' hr held).history.context).family.test ()).geometry.epsilon j =
          ((D.availability.state H.context).family.test ()).geometry.epsilon j ∧
        ∀ u, (((D.availability.state (step H R' hr held).history.context).family.test ()).geometry.room sign j).start < u →
          (((D.availability.state H.context).family.test ()).geometry.room sign j).start < u →
          (((D.availability.state (step H R' hr held).history.context).family.test ()).geometry.room sign j).good u =
            (((D.availability.state H.context).family.test ()).geometry.room sign j).good u
    rw [(step H R' hr held).context]
    exact D.availability.joins H.context _ (step H R' hr held).contextExtension (step H R' hr held).contextWords sign j hj
  · intro H R' hr held sign j hj hjm z hz hstart
    change j ∈ (D.availability.state H.context).request.retainedJoins at hj
    rw [rooms] at hz
    rw [rooms] at hstart ⊢
    rw [(step H R' hr held).context] at hz
    exact D.availability.join_collars H.context _ (step H R' hr held).contextExtension (step H R' hr held).contextWords sign j hj hjm z hz hstart
  · intro K T
    let M : Fin 0 → Fin n → ℝ := Fin.elim0
    have hM : ∀ q, OrdinaryConstraint b M (fun j => (T.point q (Fin.castAdd k j) : ℂ)) :=
      fun _ e => Fin.elim0 e
    let S := framePolyCommonSubspaceFamily D Src prepare refines W L
      A index hindex p Q g hQ hrule K T 0 M hM
    let I := (framePolyCommonTests D A p prepare refines Q hQ K T g M S).val
    let Hs := framePolyCommonHistories D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hrule K T M S
    exact ⟨I, Hs.val, fun q =>
      ⟨(Hs.property q).2.2.1, (Hs.property q).2.2.2.1, (Hs.property q).2.2.2.2.1⟩⟩

#print axioms framePolyAvailability

end Hilbert16.FramePolynomial
