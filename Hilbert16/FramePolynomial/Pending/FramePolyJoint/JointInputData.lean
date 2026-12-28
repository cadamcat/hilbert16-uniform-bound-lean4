import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
/-!
# Joint input evaluations on a common frame

Source: 03-separation.tex:174–204; 04-calculus.tex:305–313,407–452.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section JointInputs

variable {Q : PacketRequest m n k b} {ι : Type} {U : ControlledPacketTests F b Q ι}
  {u : ℕ} {Z : Fin u → FrameAtom C}
  {seed : ∀ e i, PacketEvaluation (Z e).core (U.test i)}
  {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin u),
    PacketEvaluation (Z e).core T → Prop}

/-- The context member's actual re-evaluation, read on the context core. -/
def frameJointContext (B : FrameEstimates U u Z seed Good) (c₀ : Fin u)
    (hc₀ : (Z c₀).core = C) (i : ι) : PacketEvaluation C (U.test i) :=
  evaluationCastCore hc₀ (B.evaluation c₀ i)

/-- The selected input members' actual re-evaluations, read on their input cores. -/
def frameJointInputs (A : PacketTuple C s) (B : FrameEstimates U u Z seed Good)
    (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e) (e : Fin s) (i : ι) :
    PacketEvaluation (A.core e) (U.test i) :=
  evaluationCastCore (hinp e) (B.evaluation (inp e) i)

/-- Their differentiated bounds are transported with the actual input evaluations. -/
def frameJointInputBounds (A : PacketTuple C s) (B : FrameEstimates U u Z seed Good)
    (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e) (e : Fin s) :
    DifferentiatedPacketBounds U (frameJointInputs A B inp hinp e) :=
  boundsCastCore (hinp e) (B.bounds (inp e))

/-- Common seed lifts give common lifts for the re-evaluated context and inputs. -/
theorem frameJointInputBands (A : PacketTuple C s) (B : FrameEstimates U u Z seed Good)
    (c₀ : Fin u) (hc₀ : (Z c₀).core = C)
    (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e)
    (hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j) :
    ∀ e i, (frameJointInputs A B inp hinp e i).lift = (frameJointContext B c₀ hc₀ i).lift := by
  intro e i
  funext sign j
  simp only [frameJointInputs, frameJointContext, evaluationCastCore_lift]
  exact (B.same_lifts (inp e) i sign j).trans
    ((hseed (inp e) i sign j).trans (B.same_lifts c₀ i sign j).symm)

end JointInputs

end Hilbert16.FramePolynomial
