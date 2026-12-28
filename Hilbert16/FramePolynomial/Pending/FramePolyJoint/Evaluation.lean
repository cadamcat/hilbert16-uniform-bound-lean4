import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PreparedBandOccurrence
/-! # Polynomial evaluations from a common family of frame evaluations

Source: 03-separation.tex:106–112,174–204; 04-calculus.tex:95–127,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- A finite source request passes to a frame overlay while retaining its normalization demands. -/
theorem frameOverlay_refines_left {R X O : PacketRequest m n k b}
    (hRX : R.Refines X) (hXO : X.Refines O) : R.Refines (X.frameOverlay O) := by
  have hRO := hRX.trans hXO
  rcases hRX with ⟨hl, _, hd, hu, _, _, ht, hn, _, _, _, _, _, _⟩
  rcases hRO with ⟨_, hj, _, _, hw, he, _, _, hjet, hTaylor, hb, hs, hg, hreq⟩
  exact ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hreq⟩

/-- Read an evaluation on an equal packet core. -/
def evaluationCastCore {D : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (h : D = C) (E : PacketEvaluation D T) :
    PacketEvaluation C T := h ▸ E

@[simp] theorem evaluationCastCore_lift {D : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (h : D = C) (E : PacketEvaluation D T) : (evaluationCastCore h E).lift = E.lift := by
  subst D
  rfl

section Overlay

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) (T : PacketTest F n b O)
  (context : PacketEvaluation C (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e, PacketEvaluation (A.core e)
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e, (source e).lift = context.lift)

/-- The polynomial evaluation on an output frame overlay, formed from the actual context
and input evaluations on the larger frame overlay. -/
def framePolyOverlayEvaluation :
    PacketEvaluation (framePolyCore A p)
      (T.weaken (PacketRequest.frameOverlay_refines_right hRO)) := by
  let Rc := polyTransitionClosure A p R
  let S := polyOrdinarySourceRequest A p Rc
  have hRS : R.Refines S :=
    (polyTransitionClosure_refines A p R).trans (polyOrdinarySourceRequest_refines A p Rc)
  have hSX : S.Refines (X.frameOverlay O) := frameOverlay_refines_left hsrc hXO
  have hRX : (R.frameOverlay O).Refines (X.frameOverlay O) :=
    PacketRequest.frameOverlay_mono_left O (hRS.trans hsrc)
  let Eout := polyOrdinaryEvaluationOn A p Rc hRX
    (polyTransitionClosure_refines A p R).1
    (polyTransitionClosure_refines A p R).2.2.2.1
    hSX.1 hSX.2.2.2.1 hSX.2.2.2.2.2.2.2.2.2.2.2.2.1
    (T.weaken (PacketRequest.frameOverlay_refines_right hXO)) context source bands
  exact framePolyEvaluation A p Eout (context.weaken hRX) (fun e => (source e).weaken hRX)

/-- The enlarged input request supplies every main occurrence of the
transition closure at the same point.
Source: 03-separation.tex:91–147 and 04-calculus.tex:46–77,95–158,245–313. -/
theorem framePolyOverlay_main {z : ℂ}
    (covers : ∀ e, (T.weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      (source e).domain (source e).backgroundRawDomain z)
    {sign : Bool} {α : PacketLabel m}
    (hit : T.MainDemandAt (polyTransitionClosure A p R) sign α z) :
    z ∈ (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).domain sign α := by
  let Rc := polyTransitionClosure A p R
  have hRS := (polyTransitionClosure_refines A p R).trans (polyOrdinarySourceRequest_refines A p Rc)
  have hRX := PacketRequest.frameOverlay_mono_left O (hRS.trans hsrc)
  have hSX := frameOverlay_refines_left hsrc hXO
  have hX := PacketRequest.frameOverlay_refines_right hXO
  have sourceHit := mainDemandAt_same_backstep T hX rfl hit
  refine polyOrdinaryOccurrence A p Rc hRX hSX.2.2.2.2.2.2.2.2.2.2.2.2.1
    context source bands ?_ (mainDemandAt_same_backstep _ hRX rfl sourceHit)
  intro e side label used
  apply (covers e).1 side label
  rcases used with ⟨j, v, eq, hl, hz⟩ | ⟨u, hu, rest⟩
  · exact Or.inl ⟨j, v, eq, hSX.1 hl, hz⟩
  · exact Or.inr ⟨u, hSX.2.2.2.1 u hu, rest⟩

/-- The output covers its requested main occurrences and carries the
context backgrounds at the same point, without choosing a new threshold.
Source: 04-calculus.tex:46–77,95–158,245–313. -/
theorem framePolyOverlay_coverAt {z : ℂ}
    (base : (T.weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      context.domain context.backgroundRawDomain z)
    (covers : ∀ e, (T.weaken (PacketRequest.frameOverlay_refines_right hXO)).CoverAt
      (source e).domain (source e).backgroundRawDomain z) :
    let out := framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands
    (T.weaken (PacketRequest.frameOverlay_refines_right hRO)).CoverAt
      out.domain out.backgroundRawDomain z := by
  constructor
  · intro sign α used
    apply framePolyOverlay_main A p R X O hsrc hXO hRO T context source bands covers
    have original := PacketTest.mainDemandAt_mono
      (T.ownerRegion_weaken_subset (PacketRequest.frameOverlay_refines_right hRO)) used
    rcases original with ⟨j,v,rfl,hl,hz⟩ | ⟨u,hu,rest⟩
    · exact Or.inl ⟨j,v,rfl,Finset.mem_union_left _ hl,hz⟩
    · exact Or.inr ⟨u,List.mem_append_left _ hu,rest⟩
  · have hRX : (R.frameOverlay O).Refines (X.frameOverlay O) :=
      PacketRequest.frameOverlay_mono_left O (((polyTransitionClosure_refines A p R).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc)
    exact (base.weaken hRX).2

@[simp] theorem framePolyOverlayEvaluation_lift :
    (framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).lift =
      context.lift := rfl

/-- The context cutoff is the same evaluation under the left injection. -/
@[simp] theorem framePolyOverlayEvaluation_context_cutoff_lift (c : C.Cutoff) :
    ((framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).cutoff
      (Sum.inl c)).lift = (context.cutoff c).lift := rfl

/-- Each input cutoff is the same evaluation under its input injection. -/
@[simp] theorem framePolyOverlayEvaluation_source_cutoff_lift (e : Fin s)
    (c : (A.core e).Cutoff) :
    ((framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).cutoff
      (Sum.inr ⟨e, c⟩)).lift = ((source e).cutoff c).lift := rfl

/-- Context cutoff jets are retained literally. -/
@[simp] theorem framePolyOverlayEvaluation_context_cutoff_jet (c : C.Cutoff)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).cutoff
      (Sum.inl c)).jet word z = (context.cutoff c).jet word z := rfl

/-- Input cutoff jets are retained literally. -/
@[simp] theorem framePolyOverlayEvaluation_source_cutoff_jet (e : Fin s)
    (c : (A.core e).Cutoff) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).cutoff
      (Sum.inr ⟨e, c⟩)).jet word z = ((source e).cutoff c).jet word z := rfl

/-- Background raw jets are those of the context evaluation. -/
@[simp] theorem framePolyOverlayEvaluation_backgroundRaw_jet (l : Fin m)
    (sign : Bool) (α : PacketLabel m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((framePolyOverlayEvaluation A p R X O hsrc hXO hRO T context source bands).backgroundRaw
      l sign α).jet word z = (context.backgroundRaw l sign α).jet word z := rfl

end Overlay

end Hilbert16.FramePolynomial
