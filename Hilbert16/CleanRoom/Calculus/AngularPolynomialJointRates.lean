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
import Hilbert16.CleanRoom.Calculus.AngularPolynomialSourceRates
import Hilbert16.CleanRoom.Calculus.FrameRateLosses
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawPolynomialBlocks
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSourceLosses
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.InheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInheritedSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalRawSourceContract
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceContractJoinRoom
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourcePrecision
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ThresholdSources
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # A joint polynomial preparation at a prescribed lower rate

The actual joint source contract and the canonical cuts are used on
the same evaluated polynomial over the operand block.
Source: 03-separation.tex:174–205; 04-calculus.tex:245–313,407–452.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial Hilbert16.PacketCalculus
open private columnStrengthen from Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalPreparation

variable {Tag : Type} {m n k s u : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R X O : PacketRequest m n k b} {ι : Type}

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

/-- The selected preparation, with a fixed fraction of a common
operand rate. The cuts and safe columns are inherited at the joined
threshold of the original preparation and the prescribed source read. -/
theorem preparation_with_sourceRate (P : Prep) {r : ℝ} (positive : 0 < r)
    (rates : ∀ e, r ≤ (B.bounds e).sourcePrecision)
    (columns : ∀ i v, (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
      SafeColumn (Output i) P.threshold P.constant v) :
    ∃ P' : Prep, P'.sources.sourcePrecision = r / 2 ∧
      ∀ i v, (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) →
        SafeColumn (Output i) P'.threshold P'.constant v := by
  obtain ⟨w, lam, reserve, w0, half, lam0, lam1, reserve0, reserve1, weights, reserveParts, original⟩ :=
    common_join_room_retained_half B
  obtain ⟨H, c, _, names, common, _, ⟨raw⟩⟩ :=
    frameNumericalJointRawSourceContract_with_tail A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed lam lam0 lam1
  let inherited := frameJointInheritedSources A p R X O hsrc hXO hRO T Z seed B
    c₀ hc₀ inp hinp hseed H common
  let D := frameSourceContractOfParts A p raw inherited
  have ctx : r ≤ (boundsCastCore hc₀ (B.bounds c₀)).sourcePrecision :=
    ((boundsCastCore_source_data hc₀ (B.bounds c₀)).1).symm ▸ rates c₀
  have parts (e : Fin s) : r ≤ (frameJointInputBounds A B inp hinp e).sourcePrecision :=
    ((boundsCastCore_source_data (hinp e) (B.bounds (inp e))).1).symm ▸ rates (inp e)
  let fixed := D.withPrecision positive half ctx parts
  have room := frameJointSourceContract_join_room A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
    w lam reserve lam1.le reserve0.le original fixed
  let cut : RateThreshold m := ⟨P.threshold.comparisons ++ H.comparisons⟩
  have prior (i : ι) (x : ℝ) (ready : cut.Ready (T.test i).path x) :
      P.threshold.Ready (T.test i).path x := ((RateThreshold.ready_append P.threshold H).mp ready).1
  have next (i : ι) (x : ℝ) (ready : cut.Ready (T.test i).path x) :
      H.Ready (T.test i).path x := ((RateThreshold.ready_append P.threshold H).mp ready).2
  have expressions (e) (mem : e ∈ cut.comparisons) : ∃ t ∈ T.threshold.comparisons, e.1 = t.1 := by
    rcases List.mem_append.mp mem with old | new
    · exact P.threshold_expressions e old
    · exact names e new
  let Q := preparationAbove P cut (max P.constant fixed.prefactorBound) expressions prior (le_max_left _ _)
  let D' := FrameSourceContract.strengthen (Tout := OutTests) (H' := cut) next fixed
  let result : Prep := {
    Q with
    w := w
    w_nonnegative := w0
    lam := lam
    lam_positive := lam0
    lam_lt_one := lam1
    reserve := reserve
    reserve_positive := reserve0
    reserve_lt_one := reserve1
    weight_dominates := weights
    reserve_dominates := reserveParts
    original_room := original
    c := c
    sources := D'
    constant_sources := le_max_right _ _
    source_room := FrameSourceContract.strengthen_join_room (Tout := OutTests) next fixed w reserve room }
  refine ⟨result, rfl, fun i v safe => ?_⟩
  exact columnStrengthen (columns i v safe) (prior i) (le_max_left _ _)

/-- A polynomial over a chosen block uses a common positive lower rate
and keeps the join rate of the context. -/
theorem polynomialBlock_withRates
    (G : Fin s → PacketRequest m n k b → ℝ) (G₀ : PacketRequest m n k b → ℝ)
    (growthInput : ∀ e, B.growthBound (inp e) = G e) (growthContext : B.growthBound c₀ = G₀)
    (side : frameJointRawSideNeed A p G R ≤ (X.frameOverlay O).minimumSideWeight)
    (rates : CommonFar T T.threshold) (pairs : FrameRatePairLosses B) (own : FrameRateSourceLosses B)
    (backgrounds : ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
      ∃ U : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
        (_ : t ∈ R.transitions) (_ : t.Matches sign j 0),
        UniformBackgroundTransition OutTests Output l sign j t.budget H K,
        ∀ l sign j t ht matchAt, (U l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget)
    (r : ℝ) (paid : ∀ e, r ≤ (B.bounds e).sourcePrecision) :
    ∃ (cut : RateThreshold m) (w : ℝ) (N : SourcedMember hXO hRO T B cut w (framePolyAtom A p)),
      CommonFar T cut ∧ (∀ e ∈ cut.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
      (∀ i v, cut.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
      (∀ e e', B.crossJoinWeight e e' ≤ w) ∧ NumericalSourceLossesOn N.evaluation N.bounds ∧
      N.growthBound = framePolyGrowthBound A p G G₀ ∧ (∀ i, N.evaluation i = Output i) ∧
      CanonicalSourceCuts N.bounds ∧ r / 2 ≤ N.bounds.sourcePrecision ∧
      N.bounds.joinPrecision = (B.bounds c₀).joinPrecision := by
  obtain ⟨P₀, _⟩ := frameNumericalJointPreparation_of_backgrounds A p R X O hsrc hXO hRO T Z seed B
    c₀ hc₀ inp hinp hseed backgrounds G growthInput side
  obtain ⟨P, columns⟩ := preparation_with_columns P₀
  obtain ⟨p₀, positive, _, lower⟩ := frameCommonSourcePrecision B
  obtain ⟨Q, exactSource, columns⟩ := preparation_with_sourceRate P
    (positive.trans_le (le_max_right r p₀)) (fun e => max_le (paid e) (lower e)) columns
  let N := polynomialMember Q G G₀ growthInput growthContext columns (fun _ _ h => h) le_rfl
  have far : CommonFar T Q.threshold := by
    intro x hx
    obtain ⟨d, hd, same⟩ := Q.threshold_expressions x hx
    exact same ▸ rates d hd
  refine ⟨Q.threshold, Q.w, N, far, Q.threshold_expressions, Q.ready_common, Q.weight_dominates,
    polynomial_sourceLosses_of_numerical_source Q own pairs, rfl, fun _ => rfl,
    ⟨Q.transition_canonical, Q.background_transition_canonical⟩, ?_, rfl⟩
  change r / 2 ≤ Q.sources.sourcePrecision
  rw [exactSource]
  exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)

#print axioms preparation_with_sourceRate
#print axioms polynomialBlock_withRates

end Hilbert16.CleanRoom.JointGrowth
