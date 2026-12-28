import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Numerical members with actual original source indices

Source: 03-separation.tex:149–204; 04-calculus.tex:407–429.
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

/-- A fixed member retains its source origins and fixed affine factor transport
from the original finite tuple, before any numerical loss level is chosen.
See 03-separation.tex:174–205 and 04-calculus.tex:407–452. -/
structure FrameJointNumericalMemberData (P : Prep) (y : FrameAtom C) where
  evaluation : ∀ i, PacketEvaluation y.core ((OutTests).test i)
  same_lifts : ∀ i sign j, (evaluation i).lift sign j = (seed c₀ i).lift sign j
  growthBound : PacketRequest m n k b → ℝ
  growth : ∀ S, S.Refines (R.frameOverlay O) →
    PacketLabelGrowth OutTests evaluation S (growthBound S)
  bounds : DifferentiatedPacketBounds OutTests evaluation
  ready : ∀ i v, P.threshold.Ready (T.test i).path v →
    bounds.threshold.Ready (T.test i).path v
  source_origin : ∀ (src : PacketSourceIndex bounds.toUniformPacketBounds),
    ∃ (e : Fin u) (old : PacketSourceIndex (B.bounds e).toUniformPacketBounds),
      old.member = src.member ∧ old.sign = src.sign ∧ old.band = src.band ∧
      src.term.mechanism.joinIndex = old.term.mechanism.joinIndex ∧
      src.term.cost = old.term.cost ∧ src.term.costLower = old.term.costLower ∧
      (src.term.precision = P.lam * old.term.precision ∨ src.term.precision = old.term.precision) ∧
      (∀ z ∈ src.active, P.threshold.Ready (T.test src.member).path z.re → z ∈ old.active)
  factor_transport : ∃ kappa offset : ℝ, 1 ≤ kappa ∧ 0 ≤ offset ∧
    (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
      ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ), 0 ≤ cost →
        z ∈ ((T.test i).geometry.room sign j).domain →
        (∀ e, LossFactorsAt (B.bounds e) eta c i sign j z cost) →
        LossFactorsAt bounds (kappa * eta) (kappa * c + offset) i sign j z cost) ∧
    (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
      ∀ (w : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
        (∀ e, JoinLossFactorsAt (B.bounds e) eta c w i sign j z) →
        JoinLossFactorsAt bounds (kappa * eta) (kappa * c + offset) w i sign j z)
  source_room : ∀ (src : PacketSourceIndex bounds.toUniformPacketBounds) j,
    src.term.mechanism.joinIndex = some j →
    P.w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
      bounds.joinReserve * (src.term.precision * src.term.costLower)
  column : ∀ i v,
    (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
    SafeColumn (Output i) P.threshold P.constant v →
    SafeColumn (evaluation i) bounds.threshold bounds.constant v

end Hilbert16.FramePolynomial
