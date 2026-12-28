import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AffineSourceTransitions
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ContextFormulas
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.UniformBounds
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Inherited background-label transitions of the polynomial frame

Source: 03-separation.tex:132–147; 04-calculus.tex:141–158,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem backgroundLabelFormula_nonraw (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (terms : List ℝ) :
    ∀ a ∈ (PacketFormula.backgroundLabelTransition (C := C) l sign j α terms).atoms,
      ∀ sign' β, a ≠ .raw sign' β := by
  intro a ha
  have h : a = .backgroundRaw l sign ⟨j.castSucc, α⟩ ∨
      ∃ c ∈ terms, a = .logarithm sign j j ∨
        a = .backgroundRaw l sign (PacketLabel.child j α c) := by
    simpa [PacketFormula.backgroundLabelTransition, PacketFormula.sub, PacketFormula.neg,
      PacketFormula.atoms, PacketFormula.mem_atoms_sum] using ha
  rcases h with rfl | ⟨c, _, rfl | rfl⟩ <;> intros <;> simp

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι) {u : ℕ} (Z : Fin u → FrameAtom C)
  (seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i))
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True))
  (c₀ : Fin u) (hc₀ : (Z c₀).core = C)
  (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e)
  (hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j)

local notation "Ctx" => frameJointContext B c₀ hc₀
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands
local notation "OutTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
local notation "Prep" => FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed

/-- Every requested nonzero-prefix background transition is the context's actual transition,
with its jets retained at the polynomial's common threshold and constant.
See 03-separation.tex:115–147 and 04-calculus.tex:141–158,291–304. -/
def frameJointBackgroundLabelTransition (P : Prep) (l : Fin m) (sign : Bool) (j : Fin m)
    (α : Space j.val) (t : TransitionRequest m) (ht : t ∈ (R.frameOverlay O).transitions)
    (hα : α ≠ 0) (hreq : RequestedBackgroundTransition (R.frameOverlay O) l sign j α t) :
    UniformBackgroundLabelTransition OutTests Output l sign j α t.budget P.threshold P.constant := by
  have hRX : (R.frameOverlay O).Refines (X.frameOverlay O) :=
    PacketRequest.frameOverlay_mono_left O
      (((polyTransitionClosure_refines A p R).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc)
  let Bctx := boundsCastCore hc₀ (B.bounds c₀)
  let Old := Bctx.background_label_transition l sign j α t (hRX.2.2.2.2.2.2.1 t ht) hα
    (RequestBoundsRestriction.requestedBackgroundTransition_refines hRX hreq)
  have hK : Bctx.constant ≤ P.constant := by
    rw [(boundsCastCore_source_data hc₀ (B.bounds c₀)).2.2.1]
    exact P.constant_context
  have readyCtx (i : ι) (x : ℝ) (hr : P.threshold.Ready (T.test i).path x) :
      Bctx.threshold.Ready (T.test i).path x := by
    rw [boundsCastCore_threshold]
    exact B.bounds_ready c₀ i x (P.ready_common i x hr)
  exact {
    truncation := Old.truncation
    truncation_terms := Old.truncation_terms
    evaluation := fun i => frameContextFormulaEvaluation A p R X O hsrc hXO hRO (T.test i)
      (Ctx i) (fun e => Inputs e i) (fun e => Bands e i)
      (frameContextFormula_backgroundLabelTransition A p l sign j α Old.truncation.terms.toList)
      (backgroundLabelFormula_nonraw l sign j α Old.truncation.terms.toList) ((Old.evaluation i).restrict
        (fun _ hz => ⟨hz.1,hz.2.1,readyCtx i _ hz.2.2⟩))
    estimate := fun i word hw z hz =>
      (Old.estimate i word (hRX.2.2.1 hw) z ⟨hz.1,hz.2.1,readyCtx i _ hz.2.2⟩).trans
        (mul_le_mul_of_nonneg_right hK (Real.exp_nonneg _)) }

end Hilbert16.FramePolynomial
