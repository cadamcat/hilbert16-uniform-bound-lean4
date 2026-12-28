import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderAdd
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderControl
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderInput
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceRemainderMul
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalThreshold
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Polynomial induction with the actual source family fixed

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.CleanRoom
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) {ι : Type} (T : ControlledPacketTests F b O ι)
  (context : ∀ i, PacketEvaluation C
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (source : ∀ e i, PacketEvaluation (A.core e)
    ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hXO)))
  (bands : ∀ e i, (source e i).lift = (context i).lift)

/-- Every subexpression has uniform remainder control at all its original recursive source occurrences. -/
theorem frameSourceRemainderControl_exists
    (Bctx : DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) context)
    (Bin : ∀ e, DifferentiatedPacketBounds
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e))
    (Cinput : Fin s → ℝ)
    (hG : ∀ e, PacketLabelGrowth
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (source e)
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) (Cinput e))
    (hside : 4 * (frameSourceChildGrowth A p R (∑ e : Fin s, |Cinput e|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight)
    (base : RateThreshold m)
    (payCtx : ∀ i u, base.Ready (T.test i).path u → Bctx.threshold.Ready (T.test i).path u)
    (payInput : ∀ i u e, base.Ready (T.test i).path u → (Bin e).threshold.Ready (T.test i).path u)
    (q : PacketPolynomial s) :
    ∃ W : FrameSourceRemainderControl A p R X O hsrc hXO T context source bands Bctx.threshold q,
      m = 1 → PaidByNumericalTail T base W.threshold := by
  induction q with
  | constant c =>
      obtain ⟨W, empty⟩ := frameSourceRemainderControl_constant A p R X O hsrc hXO T context source bands
        Bctx.threshold c
      exact ⟨W, fun _ => PaidByNumericalTail.of_commonFar fun d hd => by rw [empty] at hd; simp at hd⟩
  | input e =>
      exact frameSourceRemainderControl_input A p R X O hsrc hXO T context source bands
        Bctx Bin Cinput hG hside base Bctx.threshold payCtx payInput e
  | add f g ihf ihg =>
      obtain ⟨Cf, hf⟩ := ihf
      obtain ⟨Cg, hg⟩ := ihg
      obtain ⟨W, exactCut⟩ := frameSourceRemainderControl_add A p R X O hsrc hXO T context source bands
        Bctx.threshold f g Cf Cg
      exact ⟨W, fun oneBand => exactCut.symm ▸ (hf oneBand).append (hg oneBand)⟩
  | mul f g ihf ihg =>
      obtain ⟨Cf, hf⟩ := ihf
      obtain ⟨Cg, hg⟩ := ihg
      exact frameSourceRemainderControl_mul A p R X O hsrc hXO T context source bands
        Bctx Cinput hG hside f g Cf Cg base payCtx hf hg

end Hilbert16.FramePolynomial
