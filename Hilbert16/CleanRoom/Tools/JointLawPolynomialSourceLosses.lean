import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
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
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalDifferentiatedBounds
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalJointAssembly
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberConstructors
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberCrossEvent
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalMemberData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalSelectedMembers
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalSourceEvent
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.UniformBounds
import Hilbert16.FramePolynomial.RequestBoundsRestriction
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Rate and gap tails for the actual polynomial sources -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R X O : PacketRequest m n k b} {ι : Type}

private theorem sourceLossBounds_le_const {A₀ : ControlledPacketTests F b O ι}
    {E₀ : ∀ i, PacketEvaluation C (A₀.test i)} {U : UniformPacketBounds A₀ E₀}
    {D : FixedSourceLossData A₀ E₀ U} {eta c K : ℝ} {H : RateThreshold m}
    (loss : NumericalSourceLossBounds A₀ E₀ U D eta c H) (le : c ≤ K) :
    NumericalSourceLossBounds A₀ E₀ U D eta K H where
  cost_large := loss.cost_large
  cutoff_raw_loss s hn sign α word hw z hz hr use domain :=
    (loss.cutoff_raw_loss s hn sign α word hw z hz hr use domain).trans (add_le_add le_rfl le)
  cutoff_background_raw_loss s hn sign j α l hl word hw z hz hr use domain :=
    (loss.cutoff_background_raw_loss s hn sign j α l hl word hw z hz hr use domain).trans (add_le_add le_rfl le)
  cutoff_background_loss s hn l word hw z hz hr :=
    (loss.cutoff_background_loss s hn l word hw z hz hr).trans (add_le_add le_rfl le)
  cutoff_rule_loss s cut r hr hd hl cos hc mechanism word hw z hz hready :=
    (loss.cutoff_rule_loss s cut r hr hd hl cos hc mechanism word hw z hz hready).trans (add_le_add le_rfl le)
  cutoff_normalization_loss s hn r hr band word hw z hz hready :=
    (loss.cutoff_normalization_loss s hn r hr band word hw z hz hready).trans (add_le_add le_rfl le)
  cutoff_scale_loss s hn sign j l hjl z hz hr room :=
    (loss.cutoff_scale_loss s hn sign j l hjl z hz hr room).trans (add_le_add le_rfl le)
  join_normalization_loss s j hs r hr band word hw z hz hready collar :=
    (loss.join_normalization_loss s j hs r hr band word hw z hz hready collar).trans (add_le_add le_rfl le)
  later_join_normalization_loss s j hs r hr band word hw z hz hready domain :=
    (loss.later_join_normalization_loss s j hs r hr band word hw z hz hready domain).trans (add_le_add le_rfl le)
  join_factor_loss s j hs z hz hr :=
    (loss.join_factor_loss s j hs z hz hr).mono (add_le_add le_rfl le)

variable {s u : ℕ} {A : PacketTuple C s} {p : PacketPolynomial s}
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

local notation "OutTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T
  (frameJointContext B c₀ hc₀) (frameJointInputs A B inp hinp)
  (frameJointInputBands A B c₀ hc₀ inp hinp hseed)
local notation "Prep" => FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
local notation "Member" => FrameJointNumericalMemberData A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed

/-- One common rate and gap tail absorbs the sources of the actual
polynomial evaluation. Its baseline already pays every old member's baseline.
Source: 03-separation.tex:174–205; 04-calculus.tex:59–72,115–122,407–429. -/
theorem polynomial_sourceLosses_of_numerical_source (P : Prep)
    (own : FrameRateSourceLosses B) (pairs : FrameRatePairLosses B) :
    NumericalSourceLossesOn (A := OutTests) Output
      (frameJointNumericalDifferentiatedBounds A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P) := by
  classical
  obtain ⟨κ, offset, κone, offset_nonneg, transport⟩ :=
    frameJointNumericalSourceLossAt A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P
  intro ε positive
  have κpos : 0 < κ := one_pos.trans_le κone
  let η := ε / κ
  have ηpos : 0 < η := div_pos positive κpos
  choose c H nonnegative rate ownLoss using fun e => own e η ηpos
  obtain ⟨cPair, HPair, cPair_nonneg, pairRate, pairLoss⟩ := pairs η ηpos
  let tail : RateThreshold m := ⟨(List.finRange u).flatMap (fun e => (H e).comparisons) ++ HPair.comparisons⟩
  let cut : RateThreshold m := ⟨P.threshold.comparisons ++ tail.comparisons⟩
  let cAll := cPair + ∑ e, c e
  have sum_nonnegative : 0 ≤ ∑ e, c e := Finset.sum_nonneg fun e _ => nonnegative e
  have cAll_nonneg : 0 ≤ cAll := add_nonneg cPair_nonneg sum_nonnegative
  have each (e : Fin u) : c e ≤ cAll :=
    (Finset.single_le_sum (f := c) (fun e _ => nonnegative e) (Finset.mem_univ e)).trans
      (le_add_of_nonneg_left cPair_nonneg)
  have pay (i : ι) (v : ℝ) (h : cut.Ready (T.test i).path v) (e : Fin u) :
      (B.bounds e).threshold.Ready (T.test i).path v :=
    B.bounds_ready e i v (P.ready_common i v (fun d hd => h d (List.mem_append_left _ hd)))
  have ownAt (e : Fin u) := sourceLossBounds_le_const (ownLoss e) (each e)
  have ownCut (e : Fin u) := (ownAt e).imp_cut (H' := cut) (fun i v h d hd => by
    rcases List.mem_append.mp hd with base | late
    · exact pay i v h e d base
    · exact h d (List.mem_append_right _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, late⟩))))
  have pairCut (e e' : Fin u) (src : PacketSourceIndex (B.bounds e').toUniformPacketBounds) :
      CrossLossAt (B.bounds e) src cut η cAll (B.crossJoinWeight e e') := by
    have use (v : ℝ) (h : cut.Ready (T.test src.member).path v) : RateThreshold.Ready
        ⟨(B.bounds e).threshold.comparisons ++ (B.bounds e').threshold.comparisons ++ HPair.comparisons⟩
        (T.test src.member).path v := by
      intro d hd
      rcases List.mem_append.mp hd with base | late
      · rcases List.mem_append.mp base with left | right
        · exact pay src.member v h e d left
        · exact pay src.member v h e' d right
      · exact h d (List.mem_append_right _ (List.mem_append_right _ late))
    have moved := (pairLoss e e' src : CrossLossAt (B.bounds e) src _ η cPair (B.crossJoinWeight e e')).enlarge
      (le_add_of_nonneg_right sum_nonnegative) (H' :=
        ⟨(B.bounds e).threshold.comparisons ++ (B.bounds e').threshold.comparisons ++ HPair.comparisons⟩)
      (fun _ hd => hd)
    exact ⟨fun hn z hz h => moved.1 hn z hz (use z.re h),
      fun j hj z hz h => moved.2 j hj z hz (use z.re h)⟩
  let K := κ * cAll + offset
  have loss := transport η cAll K ηpos.le cAll_nonneg le_rfl cut ownCut pairCut
  have level : κ * η = ε := mul_div_cancel₀ ε κpos.ne'
  rw [level] at loss
  refine ⟨K, tail, add_nonneg (mul_nonneg κpos.le cAll_nonneg) offset_nonneg, ?_, loss⟩
  intro d hd
  rcases List.mem_append.mp hd with individual | common
  · obtain ⟨e, _, he⟩ := List.mem_flatMap.mp individual
    exact rate e d he
  · exact pairRate d common

private theorem original_sourceLosses (P : Prep) (own : FrameRateSourceLosses B) (e : Fin u) :
    let M := frameJointNumericalOriginalMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P e
    NumericalSourceLossesOn (A := OutTests) M.evaluation M.bounds := by
  intro M ε positive
  obtain ⟨c, H, hc, numerical, losses⟩ := own e ε positive
  have incl : R.Refines X := ((polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc
  let outer := PacketRequest.frameOverlay_refines_right hRO
  let inner := PacketRequest.frameOverlay_mono_left O incl
  let cut : RateThreshold m := ⟨(B.bounds e).threshold.comparisons ++ H.comparisons⟩
  have moved := RequestBoundsRestriction.restrictBounds_sourceLossBounds T outer inner rfl rfl rfl rfl
    (B.bounds e) (H := cut) losses
  exact ⟨c, H, hc, numerical, ⟨moved.cost_large, moved.cutoff_raw_loss, moved.cutoff_background_raw_loss,
    moved.cutoff_background_loss, moved.cutoff_rule_loss, moved.cutoff_normalization_loss,
    moved.cutoff_scale_loss, moved.join_normalization_loss, moved.later_join_normalization_loss,
    moved.join_factor_loss⟩⟩

private theorem sourceLosses_cast (P : Prep) {y z : FrameAtom C} (h : y = z) {M : Member P y}
    (losses : NumericalSourceLossesOn (A := OutTests) M.evaluation M.bounds) :
    let N := FrameJointNumericalMemberData.cast A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P h M
    NumericalSourceLossesOn (A := OutTests) N.evaluation N.bounds := by
  cases h
  exact losses

/-- Every fixed member of the appended frame keeps a rate-and-gap source
loss tail, on the very bounds that its evaluation uses.
Source: 03-separation.tex:174–205; 04-calculus.tex:59–72,115–122,407–429. -/
theorem selectedPolynomialFrame_rateSourceLosses (P : Prep)
    (own : FrameRateSourceLosses B) (pairs : FrameRatePairLosses B)
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (inputGrowth : ∀ e, B.growthBound (inp e) = G e) (contextGrowth : B.growthBound c₀ = G₀)
    {v : ℕ} (Y : Fin v → FrameAtom C) (pick : Fin v → Option (Fin u))
    (kept : ∀ e x, pick e = some x → Y e = Z x)
    (poly : ∀ e, pick e = none → Y e = framePolyAtom A p)
    (start : ∀ e i, PacketEvaluation (Y e).core ((OutTests).test i))
    (lifts : ∀ e i sign j, (start e i).lift sign j = (seed c₀ i).lift sign j) :
    let M := frameJointNumericalSelectedMember A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
      P G G₀ inputGrowth contextGrowth Y pick kept poly
    FrameRateSourceLosses (frameJointNumericalEstimatesOfMembers A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed P Y M start lifts) := by
  intro M e
  change NumericalSourceLossesOn (A := OutTests) (M e).evaluation (M e).bounds
  rcases matchAt : pick e with _ | x
  · rw [show M e = _ from frameJointNumericalSelectedMember_none A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed P G G₀ inputGrowth contextGrowth Y pick kept poly e matchAt]
    exact sourceLosses_cast P _ (polynomial_sourceLosses_of_numerical_source P own pairs)
  · rw [show M e = _ from frameJointNumericalSelectedMember_some A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed P G G₀ inputGrowth contextGrowth Y pick kept poly e x matchAt]
    exact sourceLosses_cast P _ (original_sourceLosses P own x)

#print axioms polynomial_sourceLosses_of_numerical_source
#print axioms selectedPolynomialFrame_rateSourceLosses

end Hilbert16.CleanRoom.JointGrowth
