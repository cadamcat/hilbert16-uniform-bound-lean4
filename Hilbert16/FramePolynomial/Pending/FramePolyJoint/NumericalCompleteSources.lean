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
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalRawSourceContract
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ProductJoinRoom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RetainedJoinRoom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceContractJoinRoom
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Complete polynomial sources from fixed numerical input bounds -/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom Hilbert16.CleanRoom.JointGrowth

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

/- Choose w, lam and reserve from common_join_room_retained before H,c.
Use frameNumericalJointRawSourceContract once at that lam.
Build inherited sources at H using its common-readiness clause, then combine
those SAME raw and inherited sources by frameSourceContractOfParts.
The existing complete-source join-room theorem pays every resulting source. -/
/-- The fixed numerical frame supplies all output sources with one retained
join payment. Source: 03-separation.tex:174–204; 04-calculus.tex:407–452. -/
theorem frameNumericalJointSourceContract_retained_with_tail :
    ∃ w lam reserve : ℝ, 0 ≤ w ∧ 0 < lam ∧ lam < 1 ∧ 0 < reserve ∧ reserve < 1 ∧
      (∀ e e', B.crossJoinWeight e e' ≤ w) ∧
      (∀ e, (B.bounds e).joinReserve ≤ reserve * lam) ∧
      (∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds) j₀,
        src.term.mechanism.joinIndex = some j₀ →
        w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j₀ ≤
          reserve * ((lam * src.term.precision) * src.term.costLower)) ∧
      ∃ (H : RateThreshold m) (c : ℝ), 0 ≤ c ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
        (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
        (FrameRatePairLosses B → PaidByNumericalTail T B.commonThreshold H) ∧
        ∃ D : FrameSourceContract A p (Tout := OutputTests) Bctx Bins Output H lam c,
          ∀ i sign j a ha word hw direction q j₀,
            ((D.sources i sign j a ha word hw direction).source q).mechanism.joinIndex = some j₀ →
            w * (T.test i).geometry.constant * (T.test i).geometry.epsilon j₀ ≤
              reserve * (((D.sources i sign j a ha word hw direction).source q).precision *
                ((D.sources i sign j a ha word hw direction).source q).costLower) := by
  obtain ⟨w, lam, reserve, hw, hlam, hlam1, hres, hres1, hcross, hres_lam, hroom⟩ :=
    common_join_room_retained B
  obtain ⟨H, c, hc, hHcomp, hHready, paid, ⟨raw⟩⟩ :=
    frameNumericalJointRawSourceContract_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      lam hlam hlam1
  let inherited :=
    frameJointInheritedSources A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed H hHready
  let D := frameSourceContractOfParts A p raw inherited
  refine ⟨w, lam, reserve, hw, hlam, hlam1, hres, hres1, hcross, hres_lam, hroom,
    H, c, hc, hHcomp, hHready, paid, D, ?_⟩
  exact frameJointSourceContract_join_room A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
    w lam reserve hlam1.le hres.le hroom D

/-- Read the same selected polynomial source estimates.
Source: 04-calculus.tex:407–452. -/
theorem frameNumericalJointSourceContract_retained :
    ∃ w lam reserve : ℝ, 0 ≤ w ∧ 0 < lam ∧ lam < 1 ∧ 0 < reserve ∧ reserve < 1 ∧
      (∀ e e', B.crossJoinWeight e e' ≤ w) ∧
      (∀ e, (B.bounds e).joinReserve ≤ reserve * lam) ∧
      (∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds) j₀,
        src.term.mechanism.joinIndex = some j₀ →
        w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j₀ ≤
          reserve * ((lam * src.term.precision) * src.term.costLower)) ∧
      ∃ (H : RateThreshold m) (c : ℝ), 0 ≤ c ∧
        (∀ e ∈ H.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
        (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
        ∃ D : FrameSourceContract A p (Tout := OutputTests) Bctx Bins Output H lam c,
          ∀ i sign j a ha word hw direction q j₀,
            ((D.sources i sign j a ha word hw direction).source q).mechanism.joinIndex = some j₀ →
            w * (T.test i).geometry.constant * (T.test i).geometry.epsilon j₀ ≤
              reserve * (((D.sources i sign j a ha word hw direction).source q).precision *
                ((D.sources i sign j a ha word hw direction).source q).costLower) := by
  obtain ⟨w, lam, reserve, hw, hlam, hlam1, positive, small, weight, baseReserve, room,
    H, c, nonnegative, names, ready, _, D, sourceRoom⟩ :=
    frameNumericalJointSourceContract_retained_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  exact ⟨w, lam, reserve, hw, hlam, hlam1, positive, small, weight, baseReserve, room,
    H, c, nonnegative, names, ready, D, sourceRoom⟩

#print axioms frameNumericalJointSourceContract_retained_with_tail

end Joint

end Hilbert16.FramePolynomial
