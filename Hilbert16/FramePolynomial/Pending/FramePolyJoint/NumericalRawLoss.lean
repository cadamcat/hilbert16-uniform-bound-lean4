import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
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
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawLossInput
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Fixed affine raw factors on a common polynomial frame -/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Filter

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

local notation "Ctx" => frameJointContext B c₀ hc₀
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands

private theorem sameDomain {D D' : PacketCore Tag F n b} {R₀ : PacketRequest m n k b}
    {U : PacketTest F n b R₀} (eq : D = D') (E : PacketEvaluation D U) :
    (evaluationCastCore eq E).domain = E.domain := by
  subst D
  rfl

/-- One fixed affine pair controls the raw jets from numerical input factors.
Source: 03-separation.tex:174–204; 04-calculus.tex:305–313,407–429. -/
theorem frameJointNumericalRawLoss_exists :
    ∃ kappa offset : ℝ, 1 ≤ kappa ∧ 0 ≤ offset ∧
      (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
        ∀ (i : ι) (sign₀ : Bool) (j₀ : Fin m) (z : ℂ) (cost : ℝ), 0 ≤ cost →
          (∀ e : Fin s, LossFactorsAt (B.bounds (inp e)) eta c i sign₀ j₀ z cost) →
          ∀ sign α, (T.test i).MainLossDemandAt R sign α z → ∀ word ∈ R.derivatives,
            z ∈ (Output i).lossDomain sign α →
            logPlusNorm (((Output i).raw sign α).jet word z) ≤
              (kappa * eta) * cost + (kappa * c + offset)) ∧
      (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
        ∀ (i : ι) (sign₀ : Bool) (j₀ : Fin m) (z : ℂ) (weight : ℝ),
          (∀ e : Fin s, JoinLossFactorsAt (B.bounds (inp e)) eta c weight i sign₀ j₀ z) →
          ∀ sign (j : Fin m) (α : Space j.val), j₀ < j →
            (T.test i).MainDemandAt R sign ⟨j.castSucc,α⟩ z → ∀ word ∈ R.derivatives,
              z ∈ ((T.test i).geometry.room sign j).domain →
              z ∈ (Output i).domain sign ⟨j.castSucc,α⟩ →
              logPlusNorm (((Output i).raw sign ⟨j.castSucc, α⟩).jet word z) ≤
                (kappa * eta) * (T.test i).path.joinCost j₀ z.re + (kappa * c + offset)) := by
  obtain ⟨M, hM, hraw⟩ := framePolyOverlay_raw_loss_of_inputs A p R X O hsrc hXO hRO T
    Ctx Inputs Bands
  have hcoef := frameRawLossCoefficients_nonnegative A p R
  let kappa : ℝ := 1 + frameRawLossSlope A p R
  let offset : ℝ := frameRawLossIntercept A p R + M
  have hkappa : 1 ≤ kappa := by dsimp only [kappa]; linarith [hcoef.1]
  have hoffset : 0 ≤ offset := add_nonneg hcoef.2 hM
  have ref := PacketRequest.frameOverlay_refines_right hXO
  refine ⟨kappa, offset, hkappa, hoffset, ?_, ?_⟩
  · intro eta c heta hc i sign₀ j₀ z cost hcost factors sign α demand word hw hd
    let Y := eta * cost + c
    have nonneg : 0 ≤ Y := add_nonneg (mul_nonneg heta hcost) hc
    have read (e : Fin s) (side : Bool) (j : Fin m) (β : Space j.val)
        (use : (T.test i).MainDemandAt X side ⟨j.castSucc, β⟩ z)
        (v) (hv : v ∈ X.derivatives)
        (below : z ∈ ((T.test i).geometry.room side j).belowSide)
        (inside : z ∈ (Inputs e i).domain side ⟨j.castSucc,β⟩) :
        logPlusNorm (((Inputs e i).raw side ⟨j.castSucc, β⟩).jet v z) ≤ Y := by
      have origin : z ∈ (B.evaluation (inp e) i).domain side ⟨j.castSucc, β⟩ := by
        rw [← sameDomain (hinp e) (B.evaluation (inp e) i)]
        exact inside
      have jet := evaluationCastCore_raw_jet (hinp e) (B.evaluation (inp e) i)
        side ⟨j.castSucc, β⟩ v z
      have hit := mainDemandAt_same_backstep (T.test i) ref rfl use
      refine (congrArg logPlusNorm jet).le.trans
        ((factors e).1 side ⟨j.castSucc, β⟩ (.inl hit) v hv ?_)
      rw [PacketEvaluation.lossDomain_castSucc]
      exact ⟨⟨(T.test i).mem_weaken_domain_of_backstep ref rfl below.1, below.2⟩, origin⟩
    refine (hraw i z Y nonneg read sign α demand word hw hd).trans (le_of_eq ?_)
    dsimp only [kappa, offset, Y]
    ring
  · intro eta c heta hc i sign₀ j₀ z weight factors sign j α hj use word hw hz hd
    let Y := eta * (T.test i).path.joinCost j₀ z.re + c
    have nonneg : 0 ≤ Y := add_nonneg (mul_nonneg heta
      (joinCost_pos_of_room (T.test i) sign j j₀ hz).le) hc
    have read (e : Fin s) (side : Bool) (l : Fin m) (β : Space l.val) (later : j₀ < l)
        (paid : (T.test i).MainDemandAt X side ⟨l.castSucc, β⟩ z) (v) (hv : v ∈ X.derivatives)
        (room : z ∈ ((T.test i).geometry.room side l).domain)
        (inside : z ∈ (Inputs e i).domain side ⟨l.castSucc,β⟩) :
        logPlusNorm (((Inputs e i).raw side ⟨l.castSucc, β⟩).jet v z) ≤ Y := by
      have origin : z ∈ (B.evaluation (inp e) i).domain side ⟨l.castSucc, β⟩ := by
        rw [← sameDomain (hinp e) (B.evaluation (inp e) i)]
        exact inside
      have jet := evaluationCastCore_raw_jet (hinp e) (B.evaluation (inp e) i)
        side ⟨l.castSucc, β⟩ v z
      exact (congrArg logPlusNorm jet).le.trans ((factors e).2.2.1 side l β later
        (mainDemandAt_same_backstep (T.test i) ref rfl paid) v hv
        ((T.test i).mem_weaken_domain_of_backstep ref rfl room) origin)
    have bound := framePolyOverlay_later_raw_loss_of_inputs A p R X O hsrc hXO hRO T Ctx Inputs Bands
      i z j₀ Y nonneg read sign j α hj use word hw hz hd
    refine bound.trans ((le_add_of_nonneg_right hM).trans (le_of_eq ?_))
    dsimp only [kappa, offset, Y]
    ring

end Hilbert16.FramePolynomial
