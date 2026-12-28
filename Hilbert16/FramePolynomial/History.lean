import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Pending.SeededHistoryState
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Polynomial histories on context families

Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- A polynomial state on one actual context history, with the prepared control
request and the original retained joins. Its evaluation and bounds use the
context family itself, weakened to the frame overlay.
Source: 03-separation.tex:78–112,1211–1287; 04-calculus.tex:34–77,95–127. -/
structure FramePolyHistory {C : PacketCore Tag F n b} (D : PacketData C)
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (prepare Q : PacketRequest m n k b → PacketRequest m n k b)
    (g : PacketRequest m n k b → ℝ) where
  input : PacketRequest m n k b
  context : D.availability.History
  prepared : (prepare (Q (framePolyControlPlan A p D input).working)).Refines
    (D.availability.state context).request
  joins : (D.availability.state context).request.retainedJoins = input.retainedJoins
  refines : (framePolyControlPlan A p D input).working.Refines
    (D.availability.state context).request
  evaluation : ∀ u, PacketEvaluation (framePolyCore A p)
    (((D.availability.state context).family.weaken
      (PacketRequest.frameOverlay_refines_right refines) rfl).test u)
  bounds : DifferentiatedPacketBounds
    ((D.availability.state context).family.weaken
      (PacketRequest.frameOverlay_refines_right refines) rfl) evaluation
  lifts : ∀ u sign j, (evaluation u).lift sign j =
    ((D.availability.state context).evaluation u).lift sign j
  growth : ∀ J : PacketRequest m n k b,
    J.Refines ((framePolyControlPlan A p D input).working.frameOverlay
      (D.availability.state context).request) →
    PacketLabelGrowth ((D.availability.state context).family.weaken
      (PacketRequest.frameOverlay_refines_right refines) rfl) evaluation J (g J)

/-- The polynomial state of a stored context history.
Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127. -/
def FramePolyHistory.state {C : PacketCore Tag F n b} {D : PacketData C}
    {A : PacketTuple C s} {p : PacketPolynomial s}
    {prepare Q : PacketRequest m n k b → PacketRequest m n k b}
    {g : PacketRequest m n k b → ℝ} (H : FramePolyHistory D A p prepare Q g) :
    PacketPathState (framePolyCore A p) where
  request := (framePolyControlPlan A p D H.input).working.frameOverlay
    (D.availability.state H.context).request
  family := (D.availability.state H.context).family.weaken
    (PacketRequest.frameOverlay_refines_right H.refines) rfl
  evaluation := H.evaluation
  bounds := H.bounds

/-- Build the polynomial history from the original library's seeds at the
supplied context history. The context family and its lifts are retained.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,245–313. -/
def framePolyHistoryOfContext {C : PacketCore Tag F n b} (D : PacketData C)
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
    (K : PacketRequest m n k b) (h : D.availability.History)
    (hPO : (prepare (Q (framePolyControlPlan A p D K).working)).Refines
      (D.availability.state h).request)
    (hjoins : (D.availability.state h).request.retainedJoins = K.retainedJoins) :
    FramePolyHistory D A p prepare Q g := by
  let seed := framePolySeededHistoryState_exists D hstates Src prepare refines W L
    A index hindex p Q g hQ hrule (framePolyControlPlan A p D K).working h hPO
  let hRO := Classical.choose seed
  let E := Classical.choose (Classical.choose_spec seed)
  have hE := Classical.choose_spec (Classical.choose_spec seed)
  exact
    { input := K
      context := h
      prepared := hPO
      joins := hjoins
      refines := hRO
      evaluation := E
      bounds := Classical.choice hE.1
      lifts := hE.2.1
      growth := hE.2.2 }

end Hilbert16.FramePolynomial
