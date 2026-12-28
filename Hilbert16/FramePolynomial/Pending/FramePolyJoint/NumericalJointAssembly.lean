import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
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
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberConstructors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberCrossEvent
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Joint estimates from fixed numerical frame members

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

local notation "Member" => FrameJointNumericalMemberData A p R X O hsrc hXO hRO T Z seed B
  c₀ hc₀ inp hinp hseed

/-- Fixed member data assemble all numerical pair events with one payable weight. -/
def frameJointNumericalEstimatesOfMembers (P : Prep) {t : ℕ}
    (Y : Fin t → FrameAtom C) (M : ∀ e, Member P (Y e))
    (seed' : ∀ e i, PacketEvaluation (Y e).core ((OutTests).test i))
    (hs : ∀ e i sign j, (seed' e i).lift sign j = (seed c₀ i).lift sign j) :
    FrameEstimates OutTests t Y seed' (fun _ _ _ _ => True) where
  evaluation := fun e => (M e).evaluation
  same_lifts := fun e i sign j => ((M e).same_lifts i sign j).trans (hs e i sign j).symm
  good_evaluation := fun _ _ => trivial
  growthBound := fun e => (M e).growthBound
  growth := fun e => (M e).growth
  bounds := fun e => (M e).bounds
  commonThreshold := P.threshold
  common_threshold_expressions := P.threshold_expressions
  common_comparisons_diverge := by
    intro i e he
    obtain ⟨v, hv, heq⟩ := P.threshold_expressions e he
    rw [heq]
    exact T.comparisons_diverge i v hv
  bounds_ready := fun e => (M e).ready
  crossJoinWeight := fun _ _ => P.w
  crossJoinWeight_nonnegative := fun _ _ => P.w_nonnegative
  cross_loss := fun e e' => frameJointNumericalMember_crossEvent A p R X O hsrc hXO hRO T Z seed B
    c₀ hc₀ inp hinp hseed P (M e) (M e')
  cross_join_room := fun _ e' => (M e').source_room
  common_join_room := ⟨P.w, P.w_nonnegative, fun _ _ => le_rfl, fun e' => (M e').source_room⟩
  common_safe_columns := fun i a ha hr => by
    obtain ⟨v, hv, hold, hout⟩ := P.columns i a
        (((T.test i).commonStart_le_weakenCut (PacketRequest.frameOverlay_refines_right hRO)).trans_lt ha) hr
    exact ⟨v, hv, fun e => (M e).column i v hold hout⟩

end Hilbert16.FramePolynomial
