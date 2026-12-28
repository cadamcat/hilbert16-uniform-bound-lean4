import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundLabelTransitions
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CopiedBackground
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalSourceEvent
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.UniformBounds
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Numerical differentiated bounds of the polynomial frame

Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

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

local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T
  (frameJointContext B c₀ hc₀) (frameJointInputs A B inp hinp)
  (frameJointInputBands A B c₀ hc₀ inp hinp hseed)
local notation "OutTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
local notation "Prep" => FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed

local notation "Uniform" => frameJointUniformBounds A p R X O hsrc hXO hRO T Z seed B
  c₀ hc₀ inp hinp hseed
local notation "FixedData" => frameJointFixedSourceLossData A p R X O hsrc hXO hRO T Z seed B
  c₀ hc₀ inp hinp hseed

/-- Assemble the fixed polynomial sources, numerical loss event and inherited
background transitions without changing the chosen preparation.
Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,407–429. -/
def frameJointNumericalDifferentiatedBounds (P : Prep) :
    DifferentiatedPacketBounds OutTests Output := by
  have hRX : (R.frameOverlay O).Refines (X.frameOverlay O) :=
    PacketRequest.frameOverlay_mono_left O
      (((polyTransitionClosure_refines A p R).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc)
  exact {
    toUniformPacketBounds := Uniform P
    fixedSourceLossData := FixedData P
    sourceLossEvent := frameJointNumericalSourceLossEvent A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed P
    background_transition := P.background_transition
    background_label_transition :=
      frameJointBackgroundLabelTransition A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P
    differentiated_background_join := by
      intro i sign j hj l word hw z hz hr
      rw [frameJoint_background_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed,
        frameJoint_background_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed]
      exact ((B.bounds c₀).differentiated_background_join i sign j hj l word (hRX.2.2.1 hw) z hz
        (B.bounds_ready c₀ i z.re (P.ready_common i z.re hr))).trans
          (mul_le_mul_of_nonneg_right P.constant_context (Real.exp_nonneg _)) }

end Hilbert16.FramePolynomial
