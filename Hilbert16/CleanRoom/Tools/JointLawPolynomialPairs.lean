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
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JoinReserve
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalJointAssembly
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberConstructors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberCrossEvent
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalSelectedMembers
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.RetainedCrossEvent
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Rate and gap tails for the polynomial's ordered-pair losses -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k s u : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R X O : PacketRequest m n k b} {ι : Type}
  {A : PacketTuple C s} {p : PacketPolynomial s}
  {hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X}
  {hXO : X.Refines O} {hRO : R.Refines O} {T : ControlledPacketTests F b O ι}
  {Z : Fin u → FrameAtom C}
  {seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i)}
  {B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True)}
  {c₀ : Fin u} {hc₀ : (Z c₀).core = C}
  {inp : Fin s → Fin u} {hinp : ∀ e, (Z (inp e)).core = A.core e}
  {hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j}

local notation "Prep" => FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
local notation "Member" => FrameJointNumericalMemberData A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
local notation "OutTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

private def memberPair (P : Prep) {y y' : FrameAtom C} (target : Member P y) (source : Member P y')
    (ε : ℝ) : Prop :=
  ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar T H ∧
    ∀ src : PacketSourceIndex source.bounds.toUniformPacketBounds,
      CrossLossAt target.bounds src
        ⟨target.bounds.threshold.comparisons ++ source.bounds.threshold.comparisons ++ H.comparisons⟩ ε K P.w

/-- When a pair's bounds pay the polynomial preparation, the common tail
of the old ordered pairs serves the new pair with the same numerical rate
and gap expressions. The actual old baselines follow from the preparation.
Source: 03-separation.tex:174–204; 04-calculus.tex:59–72,407–429. -/
theorem polynomial_pair_losses_of_numerical_source (P : Prep) {y y' : FrameAtom C}
    (target : Member P y) (source : Member P y')
    (ready : ∀ i v, target.bounds.threshold.Ready (T.test i).path v →
      source.bounds.threshold.Ready (T.test i).path v → P.threshold.Ready (T.test i).path v)
    (old : ∀ eta : ℝ, 0 < eta → ∃ (c : ℝ) (H : RateThreshold m), 0 ≤ c ∧ CommonFar T H ∧
      ∀ e e' (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds),
        NumericalCrossLossAt (B.bounds e).toUniformPacketBounds (B.bounds e).fixedSourceLossData src
          ⟨(B.bounds e).threshold.comparisons ++ (B.bounds e').threshold.comparisons ++ H.comparisons⟩
          eta c (B.crossJoinWeight e e')) (ε : ℝ) (positive : 0 < ε) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧ CommonFar T H ∧
      ∀ src : PacketSourceIndex source.bounds.toUniformPacketBounds,
        NumericalCrossLossAt target.bounds.toUniformPacketBounds target.bounds.fixedSourceLossData src
          ⟨target.bounds.threshold.comparisons ++ source.bounds.threshold.comparisons ++ H.comparisons⟩ ε K P.w := by
  obtain ⟨κ, offset, κpos, offset_nonneg, transport⟩ :=
    frameJointNumericalMember_crossLossAt A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P target source
  let η := ε / κ
  have ηpos : 0 < η := div_pos positive κpos
  obtain ⟨c, H, hc, numerical, losses⟩ := old η ηpos
  let base : RateThreshold m := ⟨B.commonThreshold.comparisons ++ H.comparisons⟩
  let cut : RateThreshold m := ⟨target.bounds.threshold.comparisons ++ source.bounds.threshold.comparisons ++ H.comparisons⟩
  have pay (i : ι) (v : ℝ) (h : cut.Ready (T.test i).path v) : P.threshold.Ready (T.test i).path v :=
    ready i v (fun d hd => h d (List.mem_append_left _ (List.mem_append_left _ hd)))
      (fun d hd => h d (List.mem_append_left _ (List.mem_append_right _ hd)))
  have read (i : ι) (v : ℝ) (h : cut.Ready (T.test i).path v) : base.Ready (T.test i).path v := by
    intro d hd
    rcases List.mem_append.mp hd with earlier | far
    · exact P.ready_common i v (pay i v h) d earlier
    · exact h d (List.mem_append_right _ far)
  have inherit (e e' : Fin u) (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds) :
      NumericalCrossLossAt (B.bounds e).toUniformPacketBounds (B.bounds e).fixedSourceLossData src
        base η c (B.crossJoinWeight e e') := by
    have use (v : ℝ) (h : base.Ready (T.test src.member).path v) :
        RateThreshold.Ready
          ⟨(B.bounds e).threshold.comparisons ++ (B.bounds e').threshold.comparisons ++ H.comparisons⟩
          (T.test src.member).path v := by
      have common : B.commonThreshold.Ready (T.test src.member).path v :=
        fun d hd => h d (List.mem_append_left _ hd)
      intro d hd
      rcases List.mem_append.mp hd with paired | tail
      · rcases List.mem_append.mp paired with left | right
        · exact B.bounds_ready e src.member v common d left
        · exact B.bounds_ready e' src.member v common d right
      · exact h d (List.mem_append_right _ tail)
    exact ⟨fun none z hz h => (losses e e' src).1 none z hz (use z.re h),
      fun j some z hz h => (losses e e' src).2 j some z hz (use z.re h)⟩
  have h := transport η c ηpos.le hc base cut pay read inherit
  have level : κ * η = ε := mul_div_cancel₀ ε κpos.ne'
  rw [level] at h
  exact ⟨κ * c + offset, H, add_nonneg (mul_nonneg κpos.le hc) offset_nonneg, numerical, h⟩

private theorem retained_pair (P : Prep) (old : FrameRatePairLosses B) (e e' : Fin u)
    (ε : ℝ) (positive : 0 < ε) :
    memberPair P
      (frameJointNumericalOriginalMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P e)
      (frameJointNumericalOriginalMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P e') ε := by
  obtain ⟨c, H, hc, numerical, losses⟩ := old ε positive
  refine ⟨c, H, hc, numerical, fun src => ?_⟩
  have reserve (x : Fin u) := joinReserve_le_of_retained (B.bounds x) P.reserve P.lam P.reserve_positive.le
    P.lam_lt_one.le (P.reserve_dominates x)
  have incl : R.Refines X := ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  let tail : RateThreshold m :=
    ⟨(B.bounds e).threshold.comparisons ++ (B.bounds e').threshold.comparisons ++ H.comparisons⟩
  exact frameRetainedCrossLossAt T (PacketRequest.frameOverlay_refines_right hRO)
    (PacketRequest.frameOverlay_mono_left O incl) rfl rfl rfl rfl (B.bounds e) (B.bounds e')
    P.reserve (B.crossJoinWeight e e') P.w (reserve e) (reserve e') P.reserve_lt_one
    (P.weight_dominates e e') tail ε c (losses e e') src

private theorem memberThreshold_cast (P : Prep) {y z : FrameAtom C} (h : y = z) (M : Member P y) :
    (FrameJointNumericalMemberData.cast A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P h M).bounds.threshold =
      M.bounds.threshold := by
  cases h
  rfl

private theorem memberPair_cast (P : Prep) {y y' z z' : FrameAtom C}
    (h : y = z) (h' : y' = z') {M : Member P y} {N : Member P y'} {ε : ℝ}
    (loss : memberPair P M N ε) : memberPair P
      (FrameJointNumericalMemberData.cast A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P h M)
      (FrameJointNumericalMemberData.cast A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P h' N) ε := by
  cases h
  cases h'
  exact loss

/-- Every selected polynomial or retained member keeps a common numerical
loss tail with every other selected member. Pairs containing the polynomial
use its prepared baseline. A pair of original members uses the literal
restriction of the old source and the enlarged payable join weight.
Source: 03-separation.tex:174–205; 04-calculus.tex:59–72,407–429. -/
theorem selectedPolynomialFrame_ratePairLosses (P : Prep) (old : FrameRatePairLosses B)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (inputGrowth : ∀ e, B.growthBound (inp e) = G e) (contextGrowth : B.growthBound c₀ = G₀)
    {v : ℕ} (Y : Fin v → FrameAtom C) (pick : Fin v → Option (Fin u))
    (kept : ∀ e x, pick e = some x → Y e = Z x)
    (poly : ∀ e, pick e = none → Y e = framePolyAtom A p)
    (start : ∀ e i, PacketEvaluation (Y e).core ((OutTests).test i))
    (lifts : ∀ e i sign j, (start e i).lift sign j = (seed c₀ i).lift sign j) :
    let M := frameJointNumericalSelectedMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P G G₀ inputGrowth contextGrowth Y pick kept poly
    FrameRatePairLosses (frameJointNumericalEstimatesOfMembers A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed P Y M start lifts) := by
  classical
  intro M ε positive
  have polyThreshold (e : Fin v) (he : pick e = none) : (M e).bounds.threshold = P.threshold := by
    rw [show M e = _ from frameJointNumericalSelectedMember_none A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed P G G₀ inputGrowth contextGrowth Y pick kept poly e he, memberThreshold_cast]
    rfl
  have each (q : Fin v × Fin v) : memberPair P (M q.1) (M q.2) ε := by
    rcases he : pick q.1 with _ | e
    · apply polynomial_pair_losses_of_numerical_source P (M q.1) (M q.2) ?_ old ε positive
      intro i v h _
      exact polyThreshold q.1 he ▸ h
    rcases he' : pick q.2 with _ | e'
    · apply polynomial_pair_losses_of_numerical_source P (M q.1) (M q.2) ?_ old ε positive
      intro i v _ h
      exact polyThreshold q.2 he' ▸ h
    rw [show M q.1 = _ from frameJointNumericalSelectedMember_some A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed P G G₀ inputGrowth contextGrowth Y pick kept poly q.1 e he,
      show M q.2 = _ from frameJointNumericalSelectedMember_some A p R X O hsrc hXO hRO T Z seed B
        c₀ hc₀ inp hinp hseed P G G₀ inputGrowth contextGrowth Y pick kept poly q.2 e' he']
    exact memberPair_cast P _ _ (retained_pair P old e e' ε positive)
  unfold memberPair at each
  choose c H nonnegative numerical losses using each
  let pairs := (Finset.univ : Finset (Fin v × Fin v)).toList
  let K := ∑ q, c q
  let tail : RateThreshold m := ⟨pairs.flatMap (fun q => (H q).comparisons)⟩
  refine ⟨K, tail, Finset.sum_nonneg fun q _ => nonnegative q, ?_, ?_⟩
  · intro d hd
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hd
    exact numerical q d hq
  · intro e e' src
    have hc : c (e, e') ≤ K := Finset.single_le_sum (f := c) (fun q _ => nonnegative q) (Finset.mem_univ _)
    apply (losses (e, e') src).enlarge hc
    intro d hd
    rcases List.mem_append.mp hd with base | more
    · exact List.mem_append_left _ base
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(e, e'), by simp [pairs], more⟩)

#print axioms polynomial_pair_losses_of_numerical_source
#print axioms selectedPolynomialFrame_ratePairLosses

end Hilbert16.CleanRoom.JointGrowth
