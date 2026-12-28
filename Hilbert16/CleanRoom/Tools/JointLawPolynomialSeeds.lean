import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialBlocks
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeed
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyPlanned
/-! # The determinations which one occurrence of a polynomial reads

An occurrence of a polynomial in a list supplies determinations of its context and of its inputs, with the cutoffs
which are given for this occurrence.
Source: `04-calculus.tex:90–109,245–313,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus

variable {Tag : Type} {m n k s v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R W : PacketRequest m n k b}

/-- A list with one more scalar, the polynomial. -/
def polyList (X : PacketTuple C s) (p : PacketPolynomial s) (Y : Fin v → FrameAtom C) : Option (Fin v) → FrameAtom C
  | none => framePolyAtom X p
  | some x => Y x

/-- The growth constants of the longer list. -/
def polyGrowths (X : PacketTuple C s) (p : PacketPolynomial s) (G : Fin v → PacketRequest m n k b → ℝ)
    (context : Fin v) (input : Fin s → Fin v) : Option (Fin v) → PacketRequest m n k b → ℝ
  | none => framePolyGrowthBound X p (G ∘ input) (G context)
  | some x => G x

/-- The members which an occurrence reads: the context and the inputs of a polynomial, or the member itself. -/
def blockMember (context : Fin v) (input : Fin s → Fin v) : Option (Fin v) → Option (Fin s) → Fin v
  | some x, _ => x
  | none, none => context
  | none, some i => input i

section Seeds

variable {X : PacketTuple C s} {p : PacketPolynomial s} {Y : Fin v → FrameAtom C}
  {context : Fin v} (isContext : (Y context).core = C) {input : Fin s → Fin v}
  (isInput : ∀ i, (Y (input i)).core = X.core i)

/-- The members read by an occurrence have the cutoffs which are supplied for it.
Source: `04-calculus.tex:90–109,291–313,407–429`. -/
def SeedReads {T : PacketTest F n b R} {T' : PacketTest F n b W} : ∀ q : Option (Fin v),
    PacketFlagEvaluation (polyList X p Y q).core T →
    (∀ o, PacketFlagEvaluation (Y (blockMember context input q o)).core T') → Prop
  | some _, E, src => ∀ c, (src none).cutoffDomain c = E.cutoffDomain c ∧
      ∀ word z, ((src none).cutoff c).jet word z = (E.cutoff c).jet word z
  | none, E, src =>
    (∀ c : C.Cutoff, (flagCastCore isContext (src none)).cutoffDomain c = E.cutoffDomain (Sum.inl c) ∧
      ∀ word z, ((flagCastCore isContext (src none)).cutoff c).jet word z = (E.cutoff (Sum.inl c)).jet word z) ∧
    ∀ (e : Fin s) (c : (X.core e).Cutoff),
      (flagCastCore (isInput e) (src (some e))).cutoffDomain c = E.cutoffDomain (Sum.inr ⟨e, c⟩) ∧
      ∀ word z, ((flagCastCore (isInput e) (src (some e))).cutoff c).jet word z =
        (E.cutoff (Sum.inr ⟨e, c⟩)).jet word z

private theorem flagCast_lift {K K' : PacketCore Tag F n b} {T : PacketTest F n b R} (h : K = K')
    (E : PacketFlagEvaluation K T) : (flagCastCore h E).lift = E.lift := by
  cases h
  rfl

private theorem flagCast_cancel {K K' : PacketCore Tag F n b} {T : PacketTest F n b R} (h : K = K')
    (E : PacketFlagEvaluation K' T) : flagCastCore h (flagCastCore h.symm E) = E := by
  cases h
  rfl

theorem agreement_cast {K K' K'' : PacketCore Tag F n b} {T : PacketTest F n b R} {T' : PacketTest F n b W}
    (h : K = K') (h' : K' = K'') (E : PacketEvaluation K T) (seed : PacketFlagEvaluation K' T')
    (old : CutoffSeedAgreement (evaluationCastCore h E) seed) :
    CutoffSeedAgreement (evaluationCastCore (h.trans h') E) (flagCastCore h' seed) := by
  cases h
  cases h'
  exact old

/-- Every occurrence supplies determinations of the members which it reads. -/
theorem blockSeed_exists {T : PacketTest F n b (R.frameOverlay W)} (q : Option (Fin v))
    (E : PacketFlagEvaluation (polyList X p Y q).core T) :
    ∃ src : ∀ o, PacketFlagEvaluation (Y (blockMember context input q o)).core (frameTestRetype T),
      (∀ o, (src o).lift = E.lift) ∧ SeedReads isContext isInput q E src := by
  cases q with
  | some x => exact ⟨fun _ => overlayBaseFlag E, fun _ => rfl, fun _ => ⟨rfl, fun _ _ => rfl⟩⟩
  | none =>
    choose factor lifts reads using fun e => frameFlagToInput X p e E
    refine ⟨fun o => match o with
      | none => flagCastCore isContext.symm (frameFlagToBase E)
      | some e => flagCastCore (isInput e).symm (factor e), ?_, ?_, ?_⟩
    · rintro (_ | e)
      · exact flagCast_lift _ _
      · exact (flagCast_lift _ _).trans (lifts e)
    · intro c
      change (flagCastCore isContext (flagCastCore isContext.symm (frameFlagToBase E))).cutoffDomain c = _ ∧
        ∀ word z, ((flagCastCore isContext (flagCastCore isContext.symm (frameFlagToBase E))).cutoff c).jet word z = _
      rw [flagCast_cancel isContext]
      exact ⟨rfl, fun _ _ => rfl⟩
    · intro e c
      change (flagCastCore (isInput e) (flagCastCore (isInput e).symm (factor e))).cutoffDomain c = _ ∧
        ∀ word z, ((flagCastCore (isInput e) (flagCastCore (isInput e).symm (factor e))).cutoff c).jet word z = _
      rw [flagCast_cancel (isInput e)]
      exact reads e c

end Seeds

#print axioms blockSeed_exists

end Hilbert16.CleanRoom.JointGrowth
