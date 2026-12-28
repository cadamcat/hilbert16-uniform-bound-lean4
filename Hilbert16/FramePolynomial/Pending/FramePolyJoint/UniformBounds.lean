import Hilbert16.Blueprint.Controls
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
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CopiedBackground
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.FrameCoverage
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# Uniform bounds of the actual polynomial frame

Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,245–313.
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
local notation "Tout" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
local notation "Prep" => FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed

/-- The compatible quantitative data give the complete uniform bounds, with literal
source decompositions and the context's background precisions.
See 04-calculus.tex:46–71,141–158,245–253,291–313. -/
def frameJointUniformBounds (P : Prep) : UniformPacketBounds Tout Output := by
  have hRX : (R.frameOverlay O).Refines (X.frameOverlay O) :=
    PacketRequest.frameOverlay_mono_left O
      (((polyTransitionClosure_refines A p R).trans
        (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))).trans hsrc)
  have readyCtx (i : ι) (x : ℝ) (hr : P.threshold.Ready (T.test i).path x) :
      (B.bounds c₀).threshold.Ready (T.test i).path x :=
    B.bounds_ready c₀ i x (P.ready_common i x hr)
  exact {
    constant := P.constant
    constant_positive := P.constant_positive
    threshold := P.threshold
    threshold_expressions := P.threshold_expressions
    coverage := fun i z time =>
      frameJointOutputCoverage A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
        i z ⟨time.1, P.ready_common i z.re time.2⟩
    comparisons_diverge := by
      intro i e he
      obtain ⟨v, hv, heq⟩ := P.threshold_expressions e he
      rw [heq]
      exact T.comparisons_diverge i v hv
    raw_growth := P.growth.raw_growth
    side_growth := P.growth.side_growth
    background_raw_growth := P.growth.background_raw_growth
    background_raw_side := P.growth.background_raw_side
    background_jets := by
      obtain ⟨K, hK⟩ := (B.bounds c₀).background_jets
      refine ⟨K, ?_⟩
      intro i sign j l word hw z hz hr
      rw [frameJoint_background_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed]
      exact hK i sign j l word (hRX.2.2.1 hw) z hz (readyCtx i _ hr)
    safe_columns := by
      intro i a hs hr
      obtain ⟨v, hv, _, hcol⟩ := P.columns i a
        (((T.test i).commonStart_le_weakenCut (PacketRequest.frameOverlay_refines_right hRO)).trans_lt hs) hr
      exact ⟨v, hv, hcol⟩
    transition := P.transition
    joinPrecision := (B.bounds c₀).joinPrecision
    joinPrecision_positive := (B.bounds c₀).joinPrecision_positive
    fringePrecision := (B.bounds c₀).fringePrecision
    fringePrecision_positive := (B.bounds c₀).fringePrecision_positive
    background_join := by
      intro i sign j hj l z hz hr
      rw [frameJoint_background_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed,
        frameJoint_background_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed]
      exact ((B.bounds c₀).background_join i sign j hj l z hz (readyCtx i _ hr)).trans
        (mul_le_mul_of_nonneg_right P.constant_context (Real.exp_nonneg _))
    background_fringe := by
      intro i sign j hj l z hz hr
      rw [frameJoint_background_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed,
        frameJoint_background_jet A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed]
      exact ((B.bounds c₀).background_fringe i sign j hj l z hz (readyCtx i _ hr)).trans
        (mul_le_mul_of_nonneg_right P.constant_context (Real.exp_nonneg _))
    sourceCount := P.sources.sourceCount
    sourcePrecision := P.sources.sourcePrecision
    sourcePrecision_positive := P.sources.sourcePrecision_positive
    sources := P.sources.sources
    source_count := P.sources.source_count
    source_precision := P.sources.source_precision
    source_prefactor := fun i sign j a ha word hw direction q =>
      (P.sources.source_prefactor i sign j a ha word hw direction q).trans P.constant_sources
    source_cost_lower := P.sources.source_cost_lower }

/-- The constructed bounds retain the complete source family and quantitative data literally. -/
theorem frameJointUniformBounds_data (P : Prep) :
    (frameJointUniformBounds A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P).threshold =
      P.threshold ∧
    (frameJointUniformBounds A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P).constant =
      P.constant ∧
    (frameJointUniformBounds A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P).sources =
      P.sources.sources ∧
    (frameJointUniformBounds A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P).joinPrecision =
      (B.bounds c₀).joinPrecision ∧
    (frameJointUniformBounds A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P).fringePrecision =
      (B.bounds c₀).fringePrecision :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The source truncation of each raw transition survives uniform assembly. -/
theorem frameJointUniformBounds_transition_canonical (P : Prep) (t : TransitionRequest m)
    (ht : t ∈ (R.frameOverlay O).transitions) :
    ((frameJointUniformBounds A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P).transition
      t ht).truncation =
        sourcePrefixTruncation (framePolyCore A p).tree t.sign t.band t.prefixValues t.budget :=
  P.transition_canonical t ht

/-- The common weight is payable at every actual source precision of the assembled bounds. -/
theorem frameJointUniformBounds_source_room (P : Prep)
    (src : PacketSourceIndex
      (frameJointUniformBounds A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed P))
    (j : Fin m) (hj : src.term.mechanism.joinIndex = some j) :
    P.w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
      P.reserve * (src.term.precision * src.term.costLower) :=
  P.source_room src.member src.sign src.band src.atom src.requested src.word src.word_requested
    src.direction src.index j hj

end Hilbert16.FramePolynomial
