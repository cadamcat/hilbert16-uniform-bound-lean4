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
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JoinReserve
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointGrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalDifferentiatedBounds
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalFactorData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalFactorLoss
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.OriginalSourceOrigins
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RetainedJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RetainedMembers
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Original and polynomial numerical frame members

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

include hsrc in
private theorem numericalJointRequest_refines : R.Refines X :=
  ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc

local notation "hRX" => numericalJointRequest_refines A p R X hsrc
local notation "hov" => PacketRequest.frameOverlay_mono_left O hRX

/-- Original members keep their source families and the enlarged common reserve. -/
def frameJointNumericalOriginalEstimates (P : Prep) :
    FrameEstimates OutTests u Z (fun e i => (seed e i).weaken hov) (fun _ _ _ _ => True) :=
  frameRetainedJointEstimates T hXO hRX B P.reserve P.lam P.w
    (fun e => joinReserve_le_of_retained (B.bounds e) P.reserve P.lam P.reserve_positive.le
      P.lam_lt_one.le (P.reserve_dominates e))
    P.reserve_lt_one P.reserve_positive.le P.lam_lt_one.le P.w_nonnegative
    P.weight_dominates P.original_room

local notation "Small" => frameJointNumericalOriginalEstimates A p R X O hsrc hXO hRO T Z seed B
  c₀ hc₀ inp hinp hseed

/-- An original numerical member has literal source origins and identity factor transport.
See 03-separation.tex:174–205 and 04-calculus.tex:291–313,407–452. -/
def frameJointNumericalOriginalMember (P : Prep) (e : Fin u) : Member P (Z e) := by
  let S := Small P
  have hle (e : Fin u) : (B.bounds e).joinReserve ≤ P.reserve :=
    joinReserve_le_of_retained (B.bounds e) P.reserve P.lam P.reserve_positive.le
      P.lam_lt_one.le (P.reserve_dominates e)
  let old (src : PacketSourceIndex (S.bounds e).toUniformPacketBounds) :=
    FrameRestriction.retainedIndex T (PacketRequest.frameOverlay_refines_right hRO) hov rfl rfl rfl rfl
      (B.bounds e) P.reserve (hle e) P.reserve_lt_one src
  refine {
    evaluation := S.evaluation e
    same_lifts := fun i sign j => (B.same_lifts e i sign j).trans (hseed e i sign j)
    growthBound := B.growthBound e
    growth := S.growth e
    bounds := S.bounds e
    ready := fun i v hr => B.bounds_ready e i v (P.ready_common i v hr)
    source_origin := fun src => ⟨e, old src, rfl, rfl, rfl, rfl, rfl, rfl,
      Or.inr rfl, fun _ hz _ =>
        (FrameRestriction.retainedIndex_data T (PacketRequest.frameOverlay_refines_right hRO)
          hov rfl rfl rfl rfl (B.bounds e) P.reserve (hle e) P.reserve_lt_one src).2.2.2.1 hz⟩
    factor_transport := ?_
    source_room := fun src j hj => S.cross_join_room e e src j hj
    column := fun i v hc _ => FrameRestriction.retainedBounds_safeColumn T
      (PacketRequest.frameOverlay_refines_right hRO) hov rfl rfl rfl rfl (B.bounds e) P.reserve
        (hle e) P.reserve_lt_one i v (hc e) }
  refine ⟨1, 0, le_rfl, le_rfl, ?_, ?_⟩
  · intro eta c _ _ i sign j z cost _ _ hf
    simpa only [one_mul, add_zero, S, frameJointNumericalOriginalEstimates,
      frameRetainedJointEstimates] using FrameRestriction.retainedBounds_lossFactors T
      (PacketRequest.frameOverlay_refines_right hRO) hov rfl rfl rfl rfl (B.bounds e) P.reserve
        (hle e) P.reserve_lt_one eta c i sign j z cost (hf e)
  · intro eta c _ _ w i sign j z hf
    simpa only [one_mul, add_zero, S, frameJointNumericalOriginalEstimates,
      frameRetainedJointEstimates] using FrameRestriction.retainedBounds_joinFactors T
      (PacketRequest.frameOverlay_refines_right hRO) hov rfl rfl rfl rfl (B.bounds e) P.reserve
        (hle e) P.reserve_lt_one eta c w i sign j z (hf e)

/-- The polynomial numerical member keeps its actual bounds, sources and normalizations.
See 03-separation.tex:174–205 and 04-calculus.tex:291–313,407–452. -/
def frameJointNumericalPolynomialMember (P : Prep)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀) :
    Member P (framePolyAtom A p) := by
  let D := frameJointNumericalDifferentiatedBounds A p R X O hsrc hXO hRO T Z seed B
    c₀ hc₀ inp hinp hseed P
  refine {
    evaluation := Output
    same_lifts := ?_
    growthBound := framePolyGrowthBound A p G G₀
    growth := frameJointGrowthTransport A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed G G₀ hG hG₀
    bounds := D
    ready := fun _ _ hr => hr
    source_origin := ?_
    factor_transport := ?_
    source_room := fun src j hj => P.source_room src.member src.sign src.band src.atom src.requested
      src.word src.word_requested src.direction src.index j hj
    column := fun _ _ _ hc => hc }
  · intro i sign j
    change (frameJointContext B c₀ hc₀ i).lift sign j = _
    rw [frameJointContext, evaluationCastCore_lift]
    exact B.same_lifts c₀ i sign j
  · intro src
    obtain ⟨e, old, hmember, hsign, hband, hjoin, hcost, hlower, hprecision, hactive⟩ :=
      frameJointSource_original A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
        P.sources src.member src.sign src.band src.atom src.requested src.word src.word_requested
        src.direction src.index
    exact ⟨e, old, hmember, hsign, hband, hjoin, hcost, hlower, hprecision,
      fun z hz hr => hactive z
        ((T.test src.member).weaken_domain_subset (PacketRequest.frameOverlay_refines_right hRO)
          (PacketSourceIndex.mem_room_of_mem_active hz)) hr hz.2⟩
  · obtain ⟨kappa, offset, hkappa, hoffset, hcut, hjoin⟩ :=
      frameJointNumericalFactorLoss_exists A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
    refine ⟨kappa, offset, hkappa, hoffset, ?_, ?_⟩
    · intro eta c heta hc i sign j z cost hcost hz hf
      exact hcut eta c heta hc i sign j z cost hcost hz (hf c₀) (fun e => hf (inp e))
    · intro eta c heta hc w i sign j z hf
      exact hjoin eta c heta hc i sign j z w (hf c₀) (fun e => hf (inp e))

end Hilbert16.FramePolynomial
