import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointNormalization
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Background jets retained by polynomial frame evaluations

Source: 04-calculus.tex:95–100,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C D : PacketCore Tag F n b} {s : ℕ}

/-- Core equality preserves every background jet. -/
@[simp] theorem evaluationCastCore_background_jet {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (h : D = C) (E : PacketEvaluation D T)
    (sign : Bool) (j l : Fin m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((evaluationCastCore h E).background sign j l).jet word z =
      (E.background sign j l).jet word z := by
  subst D
  rfl

/-- Core equality preserves the background raw domains. -/
@[simp] theorem evaluationCastCore_backgroundRawDomain {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (h : D = C) (E : PacketEvaluation D T) :
    (evaluationCastCore h E).backgroundRawDomain = E.backgroundRawDomain := by
  subst D
  rfl

/-- Core equality preserves every background raw jet. -/
@[simp] theorem evaluationCastCore_backgroundRaw_jet {R : PacketRequest m n k b}
    {T : PacketTest F n b R} (h : D = C) (E : PacketEvaluation D T)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((evaluationCastCore h E).backgroundRaw l sign α).jet word z =
      (E.backgroundRaw l sign α).jet word z := by
  subst D
  rfl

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

/-- The output and the original context have identical background jets. -/
theorem frameJoint_background_jet (i : ι) (sign : Bool) (j l : Fin m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((Output i).background sign j l).jet word z =
      ((B.evaluation c₀ i).background sign j l).jet word z := by
  change ((evaluationCastCore hc₀ (B.evaluation c₀ i)).background sign j l).jet word z = _
  exact evaluationCastCore_background_jet hc₀ _ sign j l word z

/-- The output retains the original context's background raw domains. -/
theorem frameJoint_backgroundRawDomain (i : ι) :
    (Output i).backgroundRawDomain = (B.evaluation c₀ i).backgroundRawDomain := by
  change (evaluationCastCore hc₀ (B.evaluation c₀ i)).backgroundRawDomain = _
  exact evaluationCastCore_backgroundRawDomain hc₀ _

/-- The output retains every original context background raw jet. -/
theorem frameJoint_backgroundRaw_jet (i : ι) (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((Output i).backgroundRaw l sign α).jet word z =
      ((B.evaluation c₀ i).backgroundRaw l sign α).jet word z := by
  change ((evaluationCastCore hc₀ (B.evaluation c₀ i)).backgroundRaw l sign α).jet word z = _
  exact evaluationCastCore_backgroundRaw_jet hc₀ _ l sign α word z

end Hilbert16.FramePolynomial
