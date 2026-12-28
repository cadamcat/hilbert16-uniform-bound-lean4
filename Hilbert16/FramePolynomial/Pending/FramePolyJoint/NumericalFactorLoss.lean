import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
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
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CopiedBackground
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointNormalization
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalFactorData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalRawLoss
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Fixed numerical factor transport on a polynomial frame -/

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

local notation "OutputTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

/- Use the fixed pair from frameJointNumericalRawLoss_exists.
Copy background and normalization jets from the actual context member,
using overlay refinement for requested labels, normalizations and words.
Since kappa >= 1 and offset >= 0, enlarge only the numerical tail.
For current normalizations retain weight times the same scale unchanged;
use the later raw estimate for the raw part of JoinFactorsBoundedAt. -/
private theorem affine_tail_le {kappa offset eta c U : ℝ}
    (hkappa : 1 ≤ kappa) (hoffset : 0 ≤ offset)
    (heta : 0 ≤ eta) (hc : 0 ≤ c) (hU : 0 ≤ U) :
    eta * U + c ≤ (kappa * eta) * U + (kappa * c + offset) := by
  have hetaU : 0 ≤ eta * U := mul_nonneg heta hU
  have h1 : eta * U ≤ (kappa * eta) * U := by
    rw [mul_assoc]
    have h := mul_le_mul_of_nonneg_right hkappa hetaU
    linarith
  have h2 : c ≤ kappa * c + offset := by
    have h := mul_le_mul_of_nonneg_right hkappa hc
    linarith
  linarith

/-- A fixed affine pair transports all numerical polynomial factors while
retaining the current join weight. Source: 04-calculus.tex:407–429. -/
theorem frameJointNumericalFactorLoss_exists :
    ∃ kappa offset : ℝ, 1 ≤ kappa ∧ 0 ≤ offset ∧
      (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
        ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ), 0 ≤ cost →
          z ∈ ((T.test i).geometry.room sign j).domain →
          LossFactorsAt (B.bounds c₀) eta c i sign j z cost →
          (∀ e : Fin s, LossFactorsAt (B.bounds (inp e)) eta c i sign j z cost) →
          FramePolyNumericalLossFactorsAt A p (T := OutputTests) Output
            (kappa * eta) (kappa * c + offset) i sign j z cost) ∧
      (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
        ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (weight : ℝ),
          JoinLossFactorsAt (B.bounds c₀) eta c weight i sign j z →
          (∀ e : Fin s, JoinLossFactorsAt (B.bounds (inp e)) eta c weight i sign j z) →
          FramePolyNumericalJoinFactorsAt A p OutputTests Output
            (kappa * eta) (kappa * c + offset) weight i sign j z) := by
  obtain ⟨kappa, offset, hkappa, hoffset, hraw, hlater⟩ :=
    frameJointNumericalRawLoss_exists A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  have hRX : (R.frameOverlay O).Refines (X.frameOverlay O) :=
    PacketRequest.frameOverlay_mono_left O
      (((polyTransitionClosure_refines A p R).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc)
  have hbound (eta c : ℝ) (heta : 0 ≤ eta) (hc : 0 ≤ c) (U : ℝ) (hU : 0 ≤ U) :
      eta * U + c ≤ (kappa * eta) * U + (kappa * c + offset) :=
    affine_tail_le hkappa hoffset heta hc hU
  refine ⟨kappa, offset, hkappa, hoffset, ?_, ?_⟩
  · intro eta c heta hc i sign j z cost hcost hz hctx hinputs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro side α demand word hw hd
      have orig := (T.test i).ownerRegion_weaken_subset (PacketRequest.frameOverlay_refines_right hRO)
      exact hraw eta c heta hc i sign j z cost hcost hinputs side α
        (PacketTest.mainLossDemandAt_mono orig demand) word hw hd
    · intro sign' j' α l hα word hw use hd
      rw [frameJoint_backgroundRaw_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed]
      have hd' : z ∈ (B.evaluation c₀ i).backgroundRawDomain l sign' ⟨j'.castSucc, α⟩ := by
        rw [frameJoint_backgroundRawDomain A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed] at hd
        exact hd
      exact (hctx.2.1 sign' j' α l (RequestedBackgroundLabel.mono hRX hα)
        word (hRX.2.2.1 hw) (by obtain ⟨v,hv,rest⟩ := use; exact ⟨v,hRX.2.2.2.1 _ hv,rest⟩) hd').trans (hbound eta c heta hc cost hcost)
    · intro l word hw
      rw [frameJoint_background_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed]
      exact (hctx.2.2.1 l word (hRX.2.2.1 hw)).trans (hbound eta c heta hc cost hcost)
    · intro r hr hb word hw
      have hrX : r ∈ X.normalizations := hRX.2.2.2.2.2.2.2.1 hr
      have heq := frameJointNormalization_jet_eq A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
        c₀ i sign r hrX word z (by rw [hb]; exact hz)
      exact (congrArg logPlusNorm heq).le.trans
        ((hctx.2.2.2 r hrX hb word (hRX.2.2.1 hw)).trans (hbound eta c heta hc cost hcost))
  · intro eta c heta hc i sign j z w hctx hinputs
    let hROv := PacketRequest.frameOverlay_refines_right hRO
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr hb word hw hz
      have hrX : r ∈ X.normalizations := hRX.2.2.2.2.2.2.2.1 hr
      have heq := frameJointNormalization_jet_eq A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
        c₀ i sign r hrX word z (by rw [hb]; exact (T.test i).weaken_domain_subset hROv hz.1)
      have h := hctx.1 r hrX hb word (hRX.2.2.1 hw) hz
      have hcost := (joinCost_pos_of_room (T.test i) sign j j ((T.test i).weaken_domain_subset hROv hz.1)).le
      change _ ≤ w * (((T.test i).geometry.determination sign j).scale j z).re +
        eta * (T.test i).path.joinCost j z.re + c at h
      change logPlusNorm ((framePolyNormalization A p (Output i) sign r).jet word z) ≤
        w * (((T.test i).geometry.determination sign j).scale j z).re +
          (kappa * eta) * (T.test i).path.joinCost j z.re + (kappa * c + offset)
      rw [heq]
      linarith [h, hbound eta c heta hc ((T.test i).path.joinCost j z.re) hcost]
    · intro r hr hj word hw hz
      have hrX : r ∈ X.normalizations := hRX.2.2.2.2.2.2.2.1 hr
      have heq := frameJointNormalization_jet_eq A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
        c₀ i sign r hrX word z ((T.test i).weaken_domain_subset hROv hz)
      exact (congrArg logPlusNorm heq).le.trans
        ((hctx.2.1 r hrX hj word (hRX.2.2.1 hw) hz).trans
          (hbound eta c heta hc _ (joinCost_pos_of_room (T.test i) sign r.band j
            ((T.test i).weaken_domain_subset hROv hz)).le))
    · intro sign' l α hj hα word hw hz hd
      exact hlater eta c heta hc i sign j z w hinputs sign' l α hj
        (PacketTest.mainDemandAt_mono ((T.test i).ownerRegion_weaken_subset hROv) hα) word hw
        ((T.test i).weaken_domain_subset hROv hz) hd
    · intro sign' l α l' hj hα word hw hz use hd
      rw [frameJoint_backgroundRaw_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed]
      have hd' : z ∈ (B.evaluation c₀ i).backgroundRawDomain l' sign' ⟨l.castSucc, α⟩ := by
        rw [frameJoint_backgroundRawDomain A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed] at hd
        exact hd
      exact (hctx.2.2.2.1 sign' l α l' hj (RequestedBackgroundLabel.mono hRX hα)
        word (hRX.2.2.1 hw) hz (by obtain ⟨v,hv,rest⟩ := use; exact ⟨v,hRX.2.2.2.1 _ hv,rest⟩) hd').trans
          (hbound eta c heta hc _ (joinCost_pos_of_room (T.test i) sign' l j ((T.test i).weaken_domain_subset hROv hz)).le)
    · intro sign' l l' hj word hw hz
      rw [frameJoint_background_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed]
      exact (hctx.2.2.2.2.1 sign' l l' hj word (hRX.2.2.1 hw) hz).trans
        (hbound eta c heta hc _ (joinCost_pos_of_room (T.test i) sign' l j ((T.test i).weaken_domain_subset hROv hz)).le)
    · intro sign' l l' hj hll hz
      exact (hctx.2.2.2.2.2 sign' l l' hj hll hz).trans
        (hbound eta c heta hc _ (joinCost_pos_of_room (T.test i) sign' l j ((T.test i).weaken_domain_subset hROv hz)).le)

end Hilbert16.FramePolynomial
