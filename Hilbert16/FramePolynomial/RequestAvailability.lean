import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.CommonSelectedHistories
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.HistoryNext
import Hilbert16.FramePolynomial.Pending.CanonicalProductRule
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.InitialSourceDomainFit
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.FramePolynomial.Pending.LaterSourceRequestControls
import Hilbert16.FramePolynomial.Pending.RequestHistoryNext
import Hilbert16.FramePolynomial.Pending.RequestHistoryOfSelected
import Hilbert16.FramePolynomial.Pending.SelectedFrameOverlayMemberData
import Hilbert16.FramePolynomial.Pending.SelectedFrameOverlayProperties
import Hilbert16.FramePolynomial.Pending.SourceItemPlanFit
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestHistory
import Hilbert16.FramePolynomial.SelectedAvailability
import Hilbert16.FramePolynomial.SelectedFamilyImage
import Hilbert16.FramePolynomial.SelectedHistory
import Hilbert16.FramePolynomial.SelectedSourceGuard
import Hilbert16.OrdinaryPacketPackages.Pending.FrameSourcePreparationRoomFit
import Hilbert16.OrdinaryPacketPackages.Pending.SourcePlanUseCases
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Polynomial availability with arbitrary later request endpoints

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Keep the original planned anchor families as entire selected states.
Later states use the actual context successor and the later finite request
itself as their polynomial endpoint.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–158.
The preparation keeps the originating band of each transition.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def framePolyRequestAvailability {C : PacketCore Tag F n b} (D : PacketData C)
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
    (hSelected : FrameSelectedSourceGuard D A p prepare Q g)
    (hrule : FrameProductRule A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q g) :
    PacketAvailability (framePolyCore A p) (framePolyPlan A p D prepare refines Q hQ) := by
  let V := framePolySelectedAvailability D hstates Src prepare refines W L
    A index hindex p Q g hQ hQjoin hQtransitions hWords hPlanned hrule
  let step (H : FramePolyRequestHistory D A p prepare Q g) (R' : PacketRequest m n k b)
      (hr : LaterRequestExtension H.state.request R') (held : HeldDemandsKept H.state.request R') :=
    Classical.choice (framePolyRequestHistoryNext_exists D hstates Src prepare refines W L
      A index hindex p Q g hQ hQjoin hQtransitions hWords hrule H R' hr held
      (hSelected H R' hr held))
  refine {
    History := FramePolyRequestHistory D A p prepare Q g
    state := FramePolyRequestHistory.state
    free_rules := fun H => H.state.family.free_rules ()
    next := fun H R' hr held => (step H R' hr held).history
    requested := fun H R' hr held => (step H R' hr held).requested
    compatible := fun H R' hr held => (step H R' hr held).compatible
    initial_joins := V.initial_joins
    extension_joins := fun H R' hr held => (step H R' hr held).retained
    clock_expression := fun H => H.state.family.logarithm_comparisons _
    gap_expressions := fun H j l hjl => H.state.family.gap_comparisons j l hjl
    same_path := fun H R' hr held => (step H R' hr held).same_path
    anchor := fun H R' hr held => (step H R' hr held).anchor
    lifts := fun H R' hr held => (step H R' hr held).lifts
    joins := fun H R' hr held => (step H R' hr held).joins
    join_collars := fun H R' hr held => (step H R' hr held).join_collars
    collar_window := fun H R' hr held => (step H R' hr held).collarWindow
    through_anchors := ?_ }
  intro K T
  obtain ⟨I, history, hhistory⟩ := V.through_anchors K T
  have hselected := fun q => framePolyRequestHistoryOfSelected_exists (history q)
  choose history' hworking hcontext hstate using hselected
  refine ⟨I, history', fun q => ?_⟩
  rw [hstate q]
  exact hhistory q

#print axioms framePolyRequestAvailability

end Hilbert16.FramePolynomial
