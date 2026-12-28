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
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Quantitative source, growth and transition data of a polynomial frame

Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open scoped BigOperators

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
local notation "Bctx" => boundsCastCore hc₀ (B.bounds c₀)
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bins" => frameJointInputBounds A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands
local notation "OutTests" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl

/-- Actual sources, growth, safe columns and canonical transitions at one threshold and
constant, retaining the common join weight and its original-source payment.
See 04-calculus.tex:46–71,141–158,245–253,291–313. -/
structure FrameJointPreparation where
  threshold : RateThreshold m
  constant : ℝ
  constant_positive : 0 < constant
  threshold_expressions : ∀ e ∈ threshold.comparisons,
    ∃ t ∈ T.threshold.comparisons, e.1 = t.1
  ready_common : ∀ i x, threshold.Ready (T.test i).path x →
    B.commonThreshold.Ready (T.test i).path x
  constant_context : (B.bounds c₀).constant ≤ constant
  w : ℝ
  w_nonnegative : 0 ≤ w
  lam : ℝ
  lam_positive : 0 < lam
  lam_lt_one : lam < 1
  reserve : ℝ
  reserve_positive : 0 < reserve
  reserve_lt_one : reserve < 1
  weight_dominates : ∀ e e', B.crossJoinWeight e e' ≤ w
  reserve_dominates : ∀ e, (B.bounds e).joinReserve ≤ reserve * lam
  original_room : ∀ e (src : PacketSourceIndex (B.bounds e).toUniformPacketBounds) j,
    src.term.mechanism.joinIndex = some j →
    w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
      reserve * ((lam * src.term.precision) * src.term.costLower)
  c : ℝ
  sources : FrameSourceContract A p (Tout := OutTests) Bctx Bins Output threshold lam c
  constant_sources : sources.prefactorBound ≤ constant
  source_room : ∀ i sign j a ha word hw direction q j₀,
    ((sources.sources i sign j a ha word hw direction).source q).mechanism.joinIndex = some j₀ →
    w * (T.test i).geometry.constant * (T.test i).geometry.epsilon j₀ ≤
      reserve * (((sources.sources i sign j a ha word hw direction).source q).precision *
        ((sources.sources i sign j a ha word hw direction).source q).costLower)
  growth : PacketLabelGrowthAt OutTests Output (R.frameOverlay O) threshold constant
  columns : ∀ i a, (T.test i).geometry.commonStart < a →
    (∀ v ∈ Icc a (a + (R.frameOverlay O).safeIntervalLength), threshold.Ready (T.test i).path v) →
    ∃ v ∈ Icc a (a + (R.frameOverlay O).safeIntervalLength),
      (∀ e, SafeColumn (B.evaluation e i) (B.bounds e).threshold (B.bounds e).constant v) ∧
        SafeColumn (Output i) threshold constant v
  transition : ∀ t, t ∈ R.transitions → UniformTransition OutTests Output t threshold constant
  transition_canonical : ∀ t ht, (transition t ht).truncation =
    sourcePrefixTruncation (framePolyCore A p).tree t.sign t.band t.prefixValues t.budget
  /-- The background transition is taken for the requested sign, band and zero
  prefix. Source: 04-calculus.tex:141–158,280–304. -/
  background_transition : ∀ l sign j t, t ∈ R.transitions → t.Matches sign j 0 →
    UniformBackgroundTransition OutTests Output l sign j t.budget threshold constant
  /-- Use the fixed background truncation for the matching sign, band and prefix.
  See 03-separation.tex:115–147 and 04-calculus.tex:141–158,291–304. -/
  background_transition_canonical : ∀ l sign j t ht matchAt,
    (background_transition l sign j t ht matchAt).truncation =
      sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget

end Hilbert16.FramePolynomial
