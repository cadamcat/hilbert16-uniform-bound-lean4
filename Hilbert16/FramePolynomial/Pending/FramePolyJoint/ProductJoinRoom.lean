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
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # The retained join payment of a product source -/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section Joint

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
local notation "Bins" => frameJointInputBounds A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands

/-- An input's common join payment is preserved by every retained product of that source. -/
theorem frameJointProduct_join_room (w lam reserve : ℝ)
    (hroom : ∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds) j₀,
      src.term.mechanism.joinIndex = some j₀ →
      w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j₀ ≤
        reserve * ((lam * src.term.precision) * src.term.costLower))
    {H : RateThreshold m} {c : ℝ} {i : ι} {sign : Bool} {j : Fin m}
    (t : FrameProductSourceTerm A p
      (Tout := T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
      Bins Output i sign j H lam c)
    (j₀ : Fin m) (hj₀ : t.term.mechanism.joinIndex = some j₀) :
    w * (T.test i).geometry.constant * (T.test i).geometry.epsilon j₀ ≤
      reserve * (t.term.precision * t.term.costLower) := by
  let src := sourceIndexUncastCore (hinp t.inputIdx) (B.bounds (inp t.inputIdx)) t.origin
  have hd := sourceIndexUncastCore_data (hinp t.inputIdx) (B.bounds (inp t.inputIdx)) t.origin
  have hjoin : src.term.mechanism.joinIndex = some j₀ :=
    hd.2.2.2.2.2.2.trans (t.joinIndex_eq.symm.trans hj₀)
  have h := hroom (inp t.inputIdx) src j₀ hjoin
  change w * (T.test t.origin.member).geometry.constant *
    (T.test t.origin.member).geometry.epsilon j₀ ≤
      reserve * ((lam * src.term.precision) * src.term.costLower) at h
  calc
    w * (T.test i).geometry.constant * (T.test i).geometry.epsilon j₀ =
        w * (T.test t.origin.member).geometry.constant *
          (T.test t.origin.member).geometry.epsilon j₀ := by rw [t.member_eq]
    _ ≤ reserve * ((lam * src.term.precision) * src.term.costLower) := h
    _ = reserve * (t.term.precision * t.term.costLower) := by
      rw [hd.2.2.2.1, hd.2.2.2.2.1, t.precision_eq, t.costLower_eq]
      rfl

end Joint

end Hilbert16.FramePolynomial
