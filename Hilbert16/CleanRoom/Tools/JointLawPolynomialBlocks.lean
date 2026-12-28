import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawNumericalCrossLossAt
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSourceLosses
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FrameEstimatesOverlay
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberConstructors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ThresholdSources
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Several evaluations of one polynomial over an estimated frame

A polynomial can be read at several determinations of its cutoffs. Every reading takes its context and its inputs from
members of one estimated frame. All these readings have joint estimates together with the members of the frame: each
source comes from a source of the frame, each factor is bounded by the factors of the frame, and one column serves all.
Source: `03-separation.tex:149–205`; `04-calculus.tex:46–77,95–127,245–313,407–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open Hilbert16.Blueprint.RequestBoundsRestriction Hilbert16.Blueprint.FrameEstimateRestriction Hilbert16.FrameMaps
open scoped BigOperators

open private growthStrengthen columnStrengthen from Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalPreparation

variable {Tag : Type} {m n k s u t : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R X O : PacketRequest m n k b} {ι : Type}

section Members

variable (hXO : X.Refines O) (hRO : R.Refines O) (T : ControlledPacketTests F b O ι) {Z : Fin u → FrameAtom C}
  {seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i)}
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True))

local notation "OutTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

/-- A scalar whose sources, factors and safe columns come from the members of an estimated frame, past one common
threshold and with one payable join weight.
Source: `03-separation.tex:149–205`; `04-calculus.tex:407–452`. -/
structure SourcedMember (cut : RateThreshold m) (w : ℝ) (y : FrameAtom C) where
  evaluation : ∀ i, PacketEvaluation y.core ((OutTests).test i)
  growthBound : PacketRequest m n k b → ℝ
  growth : ∀ S, S.Refines (R.frameOverlay O) → PacketLabelGrowth OutTests evaluation S (growthBound S)
  bounds : DifferentiatedPacketBounds OutTests evaluation
  ready : ∀ i v, cut.Ready (T.test i).path v → bounds.threshold.Ready (T.test i).path v
  source_origin : ∀ src : PacketSourceIndex bounds.toUniformPacketBounds,
    ∃ (e : Fin u) (old : PacketSourceIndex (B.bounds e).toUniformPacketBounds),
      old.member = src.member ∧ old.sign = src.sign ∧ old.band = src.band ∧
      src.term.mechanism.joinIndex = old.term.mechanism.joinIndex ∧ src.term.cost = old.term.cost ∧
      ∀ z ∈ src.active, cut.Ready (T.test src.member).path z.re → z ∈ old.active
  factor_transport : ∃ kappa offset : ℝ, 1 ≤ kappa ∧ 0 ≤ offset ∧
    (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
      ∀ (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ), 0 ≤ cost →
        z ∈ ((T.test i).geometry.room sign j).domain →
        (∀ e, LossFactorsAt (B.bounds e) eta c i sign j z cost) →
        LossFactorsAt bounds (kappa * eta) (kappa * c + offset) i sign j z cost) ∧
    (∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ (w : ℝ) (i : ι) (sign : Bool) (j : Fin m) (z : ℂ),
        (∀ e, JoinLossFactorsAt (B.bounds e) eta c w i sign j z) →
        JoinLossFactorsAt bounds (kappa * eta) (kappa * c + offset) w i sign j z)
  source_room : ∀ (src : PacketSourceIndex bounds.toUniformPacketBounds) j,
    src.term.mechanism.joinIndex = some j →
    w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
      bounds.joinReserve * (src.term.precision * src.term.costLower)
  column : ∀ i v, (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
    SafeColumn (evaluation i) bounds.threshold bounds.constant v

variable {hXO hRO T B} {cut : RateThreshold m} {w : ℝ}

/-- A member of the frame, restricted to a smaller request. -/
def restrictedMember (hRX : R.Refines X) (common : ∀ i v, cut.Ready (T.test i).path v →
      B.commonThreshold.Ready (T.test i).path v)
    (room : ∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds) j,
      src.term.mechanism.joinIndex = some j →
      w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
        (B.bounds e).joinReserve * (src.term.precision * src.term.costLower)) (e : Fin u) :
    SourcedMember hXO hRO T B cut w (Z e) :=
  let outer := PacketRequest.frameOverlay_refines_right hRO
  let inner := PacketRequest.frameOverlay_mono_left O hRX
  { evaluation := fun i => (B.evaluation e i).weaken inner
    growthBound := B.growthBound e
    growth := fun S hS => packetLabelGrowth_refines T outer inner rfl rfl (B.growth e S (hS.trans inner))
    bounds := restrictBounds T outer inner rfl rfl rfl rfl (B.bounds e)
    ready := fun i v h => B.bounds_ready e i v (common i v h)
    source_origin := fun src => ⟨e, restrictIndex T outer inner rfl rfl rfl rfl (B.bounds e) src,
      rfl, rfl, rfl, rfl, rfl, fun _ hz _ => restrictIndex_active T outer inner rfl rfl rfl rfl (B.bounds e) src hz⟩
    factor_transport := by
      refine ⟨1, 0, le_rfl, le_rfl, ?_, ?_⟩
      · intro eta c _ _ i sign j z cost _ _ h
        rw [one_mul, one_mul, add_zero]
        exact lossFactorsAt_refines T outer inner rfl rfl rfl rfl (B.bounds e) eta c i sign j z cost (h e)
      · intro eta c _ _ w' i sign j z h
        rw [one_mul, one_mul, add_zero]
        exact joinLossFactorsAt_refines T outer inner rfl rfl rfl rfl (B.bounds e) eta c w' i sign j z (h e)
    source_room := fun src j hj => room e (restrictIndex T outer inner rfl rfl rfl rfl (B.bounds e) src) j hj
    column := fun _ _ h => RequestBoundsRestriction.safeColumn_refines inner rfl rfl (h e) }

end Members

section Polynomial

variable {A : PacketTuple C s} {p : PacketPolynomial s}
  {hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X}
  {hXO : X.Refines O} {hRO : R.Refines O} {T : ControlledPacketTests F b O ι} {Z : Fin u → FrameAtom C}
  {seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i)}
  {B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True)}
  {c₀ : Fin u} {hc₀ : (Z c₀).core = C} {inp : Fin s → Fin u} {hinp : ∀ e, (Z (inp e)).core = A.core e}
  {hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j}

local notation "Prep" => FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T
  (frameJointContext B c₀ hc₀) (frameJointInputs A B inp hinp)
  (frameJointInputBands A B c₀ hc₀ inp hinp hseed)
local notation "OutTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

/-- Raise the threshold and the constant of a prepared polynomial. -/
def preparationAbove (P : Prep) (H : RateThreshold m) (K : ℝ)
    (names : ∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1)
    (above : ∀ i x, H.Ready (T.test i).path x → P.threshold.Ready (T.test i).path x)
    (large : P.constant ≤ K) : Prep where
  threshold := H
  constant := K
  constant_positive := P.constant_positive.trans_le large
  threshold_expressions := names
  ready_common := fun i x h => P.ready_common i x (above i x h)
  constant_context := P.constant_context.trans large
  w := P.w
  w_nonnegative := P.w_nonnegative
  lam := P.lam
  lam_positive := P.lam_positive
  lam_lt_one := P.lam_lt_one
  reserve := P.reserve
  reserve_positive := P.reserve_positive
  reserve_lt_one := P.reserve_lt_one
  weight_dominates := P.weight_dominates
  reserve_dominates := P.reserve_dominates
  original_room := P.original_room
  c := P.c
  sources := FrameSourceContract.strengthen (Tout := OutTests) (H' := H) above P.sources
  constant_sources := P.constant_sources.trans large
  source_room := FrameSourceContract.strengthen_join_room (Tout := OutTests) above P.sources P.w P.reserve
    P.source_room
  growth := growthStrengthen P.growth above large
  columns := fun i a after ready => by
    obtain ⟨v, inside, old, out⟩ := P.columns i a after fun x hx => above i x (ready x hx)
    exact ⟨v, inside, old, columnStrengthen out (above i) large⟩
  transition := fun t ht =>
    { P.transition t ht with
      evaluation := fun i => ((P.transition t ht).evaluation i).restrict
        (fun _ hz => ⟨hz.1, hz.2.1, above i _ hz.2.2⟩)
      estimate := fun i word hw z hz =>
        ((P.transition t ht).estimate i word hw z ⟨hz.1, hz.2.1, above i _ hz.2.2⟩).trans
          (mul_le_mul_of_nonneg_right large (Real.exp_nonneg _)) }
  transition_canonical := P.transition_canonical
  background_transition := fun l sign j t ht matchAt =>
    { P.background_transition l sign j t ht matchAt with
      evaluation := fun i => ((P.background_transition l sign j t ht matchAt).evaluation i).restrict
        (fun _ hz => ⟨hz.1, hz.2.1, above i _ hz.2.2⟩)
      zero_child := fun i hj word hw z hz =>
        (P.background_transition l sign j t ht matchAt).zero_child i hj word hw z ⟨hz.1, hz.2.1, above i _ hz.2.2⟩
      estimate := fun i word hw z hz =>
        ((P.background_transition l sign j t ht matchAt).estimate i word hw z
          ⟨hz.1, hz.2.1, above i _ hz.2.2⟩).trans (mul_le_mul_of_nonneg_right large (Real.exp_nonneg _)) }
  background_transition_canonical := P.background_transition_canonical

/-- A prepared polynomial whose safe columns are the common safe columns of its frame.
Source: `03-separation.tex:149–172`; `04-calculus.tex:46–77,245–313`. -/
theorem preparation_with_columns (P : Prep) :
    ∃ P' : Prep, ∀ i v, (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
      SafeColumn (Output i) P'.threshold P'.constant v := by
  obtain ⟨H, K, _, names, _, _, _, columns⟩ :=
    frameJointPacketGrowth_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  refine ⟨preparationAbove P ⟨P.threshold.comparisons ++ H.comparisons⟩ (max P.constant K) ?_
    (fun i x h d hd => h d (List.mem_append_left _ hd)) (le_max_left _ _), fun i v safe =>
      columnStrengthen (columns i v safe) (fun x h d hd => h d (List.mem_append_right _ hd)) (le_max_right _ _)⟩
  intro e he
  rcases List.mem_append.mp he with old | new
  · exact P.threshold_expressions e old
  · exact names e new

/-- A polynomial over a block of the frame takes its sources and factors from the frame. -/
def polynomialMember (P : Prep) (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hG : ∀ e, B.growthBound (inp e) = G e) (hG₀ : B.growthBound c₀ = G₀)
    (columns : ∀ i v, (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
      SafeColumn (Output i) P.threshold P.constant v)
    {cut : RateThreshold m} {w : ℝ}
    (above : ∀ i v, cut.Ready (T.test i).path v → P.threshold.Ready (T.test i).path v) (small : w ≤ P.w) :
    SourcedMember hXO hRO T B cut w (framePolyAtom A p) :=
  let M := frameJointNumericalPolynomialMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P G G₀ hG hG₀
  { evaluation := M.evaluation
    growthBound := M.growthBound
    growth := M.growth
    bounds := M.bounds
    ready := fun i v h => M.ready i v (above i v h)
    source_origin := fun src => by
      obtain ⟨e, old, member, sign, band, join, cost, _, _, active⟩ := M.source_origin src
      exact ⟨e, old, member, sign, band, join, cost, fun z hz h => active z hz (above src.member z.re h)⟩
    factor_transport := M.factor_transport
    source_room := fun src j hj => by
      refine le_trans ?_ (M.source_room src j hj)
      have positive := (T.test src.member).geometry.constant_positive.le
      have angle := ((T.test src.member).geometry.epsilon_positive j).le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small positive) angle
    column := fun i v safe => M.column i v safe (columns i v safe) }

end Polynomial

/-- The members of a frame and finitely many readings of a polynomial have their sources, factors and safe columns
from the frame, with one numerical threshold and one payable join weight. The truncations of the polynomial are the
canonical ones and those of the members are unchanged. The background transitions of the polynomial are those of the
context, which may have further demands of its own.
Source: `03-separation.tex:132–205`; `04-calculus.tex:46–77,95–127,245–313,407–429`. -/
theorem framePoly_blocks_of_backgrounds (A : PacketTuple C s) (p : PacketPolynomial s)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
    (hXO : X.Refines O) (hR : R.Refines O)
    (hside : frameJointRawSideNeed A p G R ≤ (X.frameOverlay O).minimumSideWeight)
    (T : ControlledPacketTests F b O ι) {Z : Fin u → FrameAtom C}
    {seed : ∀ e i, PacketEvaluation (Z e).core
      ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i)}
    (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
      (fun _ _ _ _ => True))
    (lifts : ∀ x y i sign j, (seed x i).lift sign j = (seed y i).lift sign j)
    (rates : CommonFar T T.threshold) (pairs : FrameRatePairLosses B) (own : FrameRateSourceLosses B)
    {κ : Type} [Fintype κ] (context : κ → Fin u) (isContext : ∀ q, (Z (context q)).core = C)
    (input : κ → Fin s → Fin u) (isInput : ∀ q e, (Z (input q e)).core = A.core e)
    (growthInput : ∀ q e, B.growthBound (input q e) = G e) (growthContext : ∀ q, B.growthBound (context q) = G₀)
    (backgrounds : ∀ q, ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
      ∃ U : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
        (_ : t ∈ R.transitions) (_ : t.Matches sign j 0),
        UniformBackgroundTransition (T.weaken (PacketRequest.frameOverlay_refines_right hR) rfl)
          (fun i => framePolyOverlayEvaluation A p R X O hsrc hXO hR (T.test i)
            (frameJointContext B (context q) (isContext q) i) (fun e => frameJointInputs A B (input q) (isInput q) e i)
            (fun e => frameJointInputBands A B (context q) (isContext q) (input q) (isInput q)
              (fun x => lifts x (context q)) e i)) l sign j t.budget H K,
        ∀ l sign j t ht matchAt, (U l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget) :
    ∃ (cut : RateThreshold m) (w : ℝ), CommonFar T cut ∧
      (∀ e ∈ cut.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
      (∀ i v, cut.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      0 ≤ w ∧ (∀ e e', B.crossJoinWeight e e' ≤ w) ∧
      ∃ (old : ∀ e, SourcedMember hXO hR T B cut w (Z e))
        (new : κ → SourcedMember hXO hR T B cut w (framePolyAtom A p)),
        (∀ e, NumericalSourceLossesOn (old e).evaluation (old e).bounds ∧ (old e).growthBound = B.growthBound e ∧
          (∀ i, (old e).evaluation i = (B.evaluation e i).weaken (PacketRequest.frameOverlay_mono_left O
            (((polyTransitionClosure_refines A p R).trans
              (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc))) ∧
          (∀ t ht ht', ((old e).bounds.transition t ht).truncation = ((B.bounds e).transition t ht').truncation) ∧
          ∀ l sign j t ht ht' matchAt, ((old e).bounds.background_transition l sign j t ht matchAt).truncation =
            ((B.bounds e).background_transition l sign j t ht' matchAt).truncation) ∧
        ∀ q, NumericalSourceLossesOn (new q).evaluation (new q).bounds ∧
          (new q).growthBound = framePolyGrowthBound A p G G₀ ∧
          (∀ i, (new q).evaluation i = framePolyOverlayEvaluation A p R X O hsrc hXO hR (T.test i)
            (frameJointContext B (context q) (isContext q) i) (fun e => frameJointInputs A B (input q) (isInput q) e i)
            (fun e => frameJointInputBands A B (context q) (isContext q) (input q) (isInput q)
              (fun x => lifts x (context q)) e i)) ∧
          CanonicalSourceCuts (new q).bounds := by
  classical
  have prepared (q : κ) : ∃ P : FrameJointPreparation A p R X O hsrc hXO hR T Z seed B
      (context q) (isContext q) (input q) (isInput q) (fun x => lifts x (context q)),
      ∀ i v, (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
        SafeColumn (framePolyOverlayEvaluation A p R X O hsrc hXO hR (T.test i)
          (frameJointContext B (context q) (isContext q) i) (fun e => frameJointInputs A B (input q) (isInput q) e i)
          (fun e => frameJointInputBands A B (context q) (isContext q) (input q) (isInput q)
            (fun x => lifts x (context q)) e i)) P.threshold P.constant v := by
    obtain ⟨P, _⟩ := frameNumericalJointPreparation_of_backgrounds A p R X O hsrc hXO hR T Z
      seed B (context q) (isContext q) (input q) (isInput q) (fun x => lifts x (context q)) (backgrounds q) G
      (growthInput q) hside
    exact preparation_with_columns P
  choose P columns using prepared
  obtain ⟨w₀, w₀_nonnegative, dominated, room⟩ := B.common_join_room
  let cut : RateThreshold m :=
    ⟨B.commonThreshold.comparisons ++ (Finset.univ : Finset κ).toList.flatMap fun q => (P q).threshold.comparisons⟩
  let w := Finset.univ.inf' ⟨none, Finset.mem_univ _⟩ fun o : Option κ => o.elim w₀ fun q => (P q).w
  have below (e e' : Fin u) : B.crossJoinWeight e e' ≤ w := by
    refine Finset.le_inf' _ _ fun o _ => ?_
    cases o with
    | none => exact dominated e e'
    | some q => exact (P q).weight_dominates e e'
  have nonnegative : 0 ≤ w := by
    refine Finset.le_inf' _ _ fun o _ => ?_
    cases o with
    | none => exact w₀_nonnegative
    | some q => exact (P q).w_nonnegative
  have small₀ : w ≤ w₀ := Finset.inf'_le _ (Finset.mem_univ none)
  have small (q : κ) : w ≤ (P q).w := Finset.inf'_le _ (Finset.mem_univ (some q))
  have common (i : ι) (v : ℝ) (h : cut.Ready (T.test i).path v) : B.commonThreshold.Ready (T.test i).path v :=
    fun d hd => h d (List.mem_append_left _ hd)
  have above (q : κ) (i : ι) (v : ℝ) (h : cut.Ready (T.test i).path v) : (P q).threshold.Ready (T.test i).path v :=
    fun d hd => h d (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), hd⟩))
  have names : ∀ e ∈ cut.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1 := by
    intro e he
    rcases List.mem_append.mp he with old | new
    · exact B.common_threshold_expressions e old
    · obtain ⟨q, _, used⟩ := List.mem_flatMap.mp new
      exact (P q).threshold_expressions e used
  have numerical : CommonFar T cut := by
    intro e he
    obtain ⟨d, hd, same⟩ := names e he
    exact same ▸ rates d hd
  have hRX := ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  refine ⟨cut, w, numerical, names, common, nonnegative, below,
    restrictedMember hRX common fun e src j hj => ?_,
    fun q => polynomialMember (P q) G G₀ (growthInput q) (growthContext q) (columns q) (above q) (small q),
    fun e => ⟨?_, rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl⟩,
    fun q => ⟨polynomial_sourceLosses_of_numerical_source (P q) own pairs, rfl, fun _ => rfl,
      (P q).transition_canonical, (P q).background_transition_canonical⟩⟩
  · refine le_trans ?_ (room e src j hj)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right small₀
      (T.test src.member).geometry.constant_positive.le) ((T.test src.member).geometry.epsilon_positive j).le
  · intro ε positive
    obtain ⟨c, H, hc, rate, loss⟩ := own e ε positive
    exact ⟨c, H, hc, rate, restrictBounds_sourceLossBounds T (PacketRequest.frameOverlay_refines_right hR)
      (PacketRequest.frameOverlay_mono_left O hRX) rfl rfl rfl rfl (B.bounds e) loss⟩

#print axioms framePoly_blocks_of_backgrounds
end Hilbert16.CleanRoom.JointGrowth
