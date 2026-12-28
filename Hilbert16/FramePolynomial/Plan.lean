import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesLeft
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# The plan of the frame polynomial core

The control plan of the polynomial (`framePolyControlPlan`: the polynomial's truncations and child uses, the
source truncations of its tree and of the context's background atlas) on the frame overlay of a planned
context request at the base request: the library's preparation of the polynomial's prepared request, with
the buffer powers, safe interval and collar window of the request (controls that refinement does not
compare). Its families are families of the planned context request weakened to the frame overlay, the
request of the library's joint estimates.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:59–63,95–127,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The library's preparation of `X` with the buffer powers, safe interval and collar window of `R`.
Source: 04-calculus.tex:34–39,59–63. -/
def framePolyBase (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (X R : PacketRequest m n k b) : PacketRequest m n k b :=
  { prepare X with
    angularBufferPowers := R.angularBufferPowers
    safeIntervalLength := R.safeIntervalLength
    safeIntervalLength_positive := R.safeIntervalLength_positive
    collarWindowConstant := R.collarWindowConstant
    collarWindowConstant_positive := R.collarWindowConstant_positive }

/-- The base request refines the preparation (refinement does not compare the three controls). -/
theorem framePolyBase_refines (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (X R : PacketRequest m n k b) : (prepare X).Refines (framePolyBase prepare X R) :=
  ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h, Subset.rfl,
    le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩

/-- A request refining `S`, which refines `Q`, refines the frame overlay of `S` on `Q` (its normalizations
are `S`'s). -/
theorem frameOverlay_refines_of {R S Q : PacketRequest m n k b} (hRS : R.Refines S)
    (hSQ : S.Refines Q) : R.Refines (S.frameOverlay Q) := by
  have h := PacketRequest.overlay_refines_left hRS hSQ
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    hRS.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

/-- The plan `P₀` on the frame overlay of a base plan whose request has the controls of `R` that a plan
must respect (as `overlayBasePlan`, RaisedOverlay.lean, with the frame overlay).
Source: 04-calculus.tex:59–63,101–109,245–313. -/
def frameOverlayBasePlan {C Q : PacketCore Tag F n b} {R base : PacketRequest m n k b}
    (P₀ : PlannedPacketRequest Q R) (P_C : PlannedPacketRequest C base)
    (h_ref : P₀.working.Refines P_C.working)
    (hbuf : base.angularBufferPowers = R.angularBufferPowers)
    (hsafe : base.safeIntervalLength = R.safeIntervalLength)
    (hcollar : base.collarWindowConstant = R.collarWindowConstant) :
    PlannedPacketRequest Q R where
  working := P₀.working.frameOverlay P_C.working
  refines := frameOverlay_refines_of P₀.refines h_ref
  comparisons := P_C.comparisons
  comparisons_clockFree := P_C.comparisons_clockFree
  buffer_requests p hp := by
    change p ∈ P_C.working.angularBufferPowers
    apply P_C.buffer_requests
    rw [hbuf]
    exact hp
  safe_interval := by
    change P_C.working.safeIntervalLength ≤ R.safeIntervalLength
    exact P_C.safe_interval.trans (le_of_eq hsafe)
  collar_window := by
    change R.collarWindowConstant ≤ P_C.working.collarWindowConstant
    exact (le_of_eq hcollar.symm).trans P_C.collar_window
  truncation := P₀.truncation
  truncation_terms := P₀.truncation_terms
  child_use := P₀.child_use
  backgroundTruncation := P₀.backgroundTruncation
  backgroundTruncation_terms := P₀.backgroundTruncation_terms
  background_child_use := P₀.background_child_use

variable {C : PacketCore Tag F n b}

/-- The prepared request of the polynomial's control request refines the base plan's working request. -/
theorem framePolyControl_refines_base (A : PacketTuple C s) (p : PacketPolynomial s) (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R : PacketRequest m n k b) :
    (framePolyControlPlan A p D R).working.Refines
      (D.plan (framePolyBase prepare (Q (framePolyControlPlan A p D R).working) R)).working :=
  let W := (framePolyControlPlan A p D R).working
  ((((polyTransitionClosure_refines A p W).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p W))).trans (hQ W)).trans
      ((refines (Q W)).trans (framePolyBase_refines prepare (Q W) R))).trans
    (D.plan (framePolyBase prepare (Q W) R)).refines

/-- **The plan of the frame polynomial core.** The polynomial's control plan on the frame overlay of the
context's plan at the base request `framePolyBase prepare (Q W) R` (`W` the control working request, `Q` the
product rule's request, `framePolyJoint_exists`): the frame overlay `W.frameOverlay O` of the planned context
request `O` is where the library's joint estimates of the inputs and the context, at `Q W`, give the
polynomial's estimates.
Source: 03-separation.tex:78–112,149–204; 04-calculus.tex:95–127,245–313. -/
def framePolyPlan (A : PacketTuple C s) (p : PacketPolynomial s) (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R : PacketRequest m n k b) : PlannedPacketRequest (framePolyCore A p) R :=
  frameOverlayBasePlan (framePolyControlPlan A p D R)
    (D.plan (framePolyBase prepare (Q (framePolyControlPlan A p D R).working) R))
    (framePolyControl_refines_base A p D prepare refines Q hQ R) rfl rfl rfl

end Hilbert16.FramePolynomial
