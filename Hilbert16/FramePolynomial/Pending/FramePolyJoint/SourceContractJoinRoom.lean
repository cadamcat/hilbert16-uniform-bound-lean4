import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ProductJoinRoom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSources
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # The retained join payment of complete polynomial sources -/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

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
local notation "Bctx" => boundsCastCore hc₀ (B.bounds c₀)
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bins" => frameJointInputBounds A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands
local notation "OutputTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

/-- One retained join payment covers every source in a complete output contract. -/
theorem frameJointSourceContract_join_room (w lam reserve : ℝ) (hlam1 : lam ≤ 1)
    (hreserve : 0 ≤ reserve)
    (hroom : ∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds) j₀,
      src.term.mechanism.joinIndex = some j₀ →
      w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j₀ ≤
        reserve * ((lam * src.term.precision) * src.term.costLower))
    {H : RateThreshold m} {c : ℝ}
    (D : FrameSourceContract A p (Tout := OutputTests) Bctx Bins Output H lam c)
    (i : ι) (sign : Bool) (j : Fin m) (a : PacketAtom (framePolyCore A p))
    (ha : RequestedSourceObject (R.frameOverlay O) sign j a)
    (word : List (ComplexDerivativeSlot (n + k))) (hw : word ∈ (R.frameOverlay O).derivatives)
    (direction : DefectDirection (n + k))
    (q : Fin (D.sources i sign j a ha word hw direction).count)
    (j₀ : Fin m)
    (hj₀ : ((D.sources i sign j a ha word hw direction).source q).mechanism.joinIndex = some j₀) :
    w * (T.test i).geometry.constant * (T.test i).geometry.epsilon j₀ ≤
      reserve * (((D.sources i sign j a ha word hw direction).source q).precision *
        ((D.sources i sign j a ha word hw direction).source q).costLower) := by
  rcases D.origin i sign j a ha word hw direction q with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hj : t.term.mechanism.joinIndex = some j₀ := by rw [ht]; exact hj₀
    have h := frameJointProduct_join_room A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed w lam reserve hroom t j₀ hj
    simpa only [ht] using h
  · have hj : t.term.mechanism.joinIndex = some j₀ := by rw [ht]; exact hj₀
    have h := frameJointInherited_join_room A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed w lam reserve hlam1 hreserve hroom t j₀ hj
    simpa only [ht] using h

end Joint

end Hilbert16.FramePolynomial
