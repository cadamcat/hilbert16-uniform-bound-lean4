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
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawTransitions
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.TerminalThreshold
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Canonical polynomial transitions from joint frame estimates

Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.CleanRoom
open Hilbert16.Blueprint Hilbert16.PacketCalculus
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem labelGrowth_castCore {D : PacketCore Tag F n b}
    {R L : PacketRequest m n k b} {ι : Type} {T : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation D (T.test i)} {K : ℝ} (h : D = C)
    (hgrowth : PacketLabelGrowth T E L K) :
    PacketLabelGrowth T (fun i => evaluationCastCore h (E i)) L K := by
  subst D
  exact hgrowth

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
local notation "Bins" => frameJointInputBounds A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands

variable (G : Fin s → PacketRequest m n k b → ℝ)
  (hG : ∀ e, B.growthBound (inp e) = G e)

include hG in
/-- Joint estimates supply the actual polynomial transitions with canonical truncations and one common threshold. -/
theorem frameJointRawTransitions_with_terminal_tail
    (hside : 4 * (frameSourceChildGrowth A p R
      (∑ e : Fin s, |G e (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ T.threshold.comparisons, e.1 = v.1) ∧
      (∀ i x, H.Ready (T.test i).path x → B.commonThreshold.Ready (T.test i).path x) ∧
      (m = 1 → PaidByNumericalTail T B.commonThreshold H) ∧
      ∃ U : ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions),
        UniformTransition (T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
          Output t H K,
        ∀ t ht, (U t ht).truncation = sourcePrefixTruncation (framePolyCore A p).tree
          t.sign t.band t.prefixValues t.budget := by
  let Src := polyOrdinarySourceRequest A p (polyTransitionClosure A p R)
  let Bctx := boundsCastCore hc₀ (B.bounds c₀)
  have hper : ∀ e, PacketLabelGrowth
      (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) (Inputs e) Src (G e Src) := by
    intro e
    have h := B.growth (inp e) Src (frameOverlay_refines_left hsrc hXO)
    rw [hG e] at h
    exact labelGrowth_castCore (hinp e) h
  have ctxReady (i : ι) (v : ℝ) (ready : B.commonThreshold.Ready (T.test i).path v) :
      Bctx.threshold.Ready (T.test i).path v := by
    rw [boundsCastCore_threshold]
    exact B.bounds_ready c₀ i v ready
  have inputReady (i : ι) (v : ℝ) (e : Fin s) (ready : B.commonThreshold.Ready (T.test i).path v) :
      (Bins e).threshold.Ready (T.test i).path v := by
    change (boundsCastCore (hinp e) (B.bounds (inp e))).threshold.Ready (T.test i).path v
    rw [boundsCastCore_threshold]
    exact B.bounds_ready (inp e) i v ready
  obtain ⟨H₀, K, hK, hprov₀, _, paid, U₀, htrunc₀⟩ :=
    framePolyUniformTransitions_exists A p R X O hsrc hXO hRO T Ctx Inputs Bands
      Bctx Bins (fun e => G e Src) hper hside B.commonThreshold ctxReady inputReady
  let H : RateThreshold m := ⟨B.commonThreshold.comparisons ++ H₀.comparisons⟩
  have hready₀ (i : ι) (x : ℝ) (hr : H.Ready (T.test i).path x) :
      H₀.Ready (T.test i).path x := fun e he => hr e (List.mem_append_right _ he)
  refine ⟨H, K, hK, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.common_threshold_expressions e he
    · exact hprov₀ e he
  · intro i x hr e he
    exact hr e (List.mem_append_left _ he)
  · intro oneBand
    exact (PaidByNumericalTail.of_ready_imp fun _ _ h => h).append (paid oneBand)
  · let U (t : TransitionRequest m) (ht : t ∈ R.transitions) :
        UniformTransition (T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
          Output t H K :=
      { U₀ t ht with
        evaluation := fun i => ((U₀ t ht).evaluation i).restrict
          (fun _ hz => ⟨hz.1,hz.2.1,hready₀ i _ hz.2.2⟩)
        estimate := fun i word hw z hz =>
          (U₀ t ht).estimate i word hw z ⟨hz.1,hz.2.1,hready₀ i z.re hz.2.2⟩ }
    exact ⟨U, htrunc₀⟩

include hG in
/-- Canonical joint polynomial transitions at one common threshold. -/
theorem frameJointRawTransitions
    (hside : 4 * (frameSourceChildGrowth A p R
      (∑ e : Fin s, |G e (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ T.threshold.comparisons, e.1 = v.1) ∧
      (∀ i x, H.Ready (T.test i).path x → B.commonThreshold.Ready (T.test i).path x) ∧
      ∃ U : ∀ (t : TransitionRequest m) (_ht : t ∈ R.transitions),
        UniformTransition (T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl)
          Output t H K,
        ∀ t ht, (U t ht).truncation = sourcePrefixTruncation (framePolyCore A p).tree
          t.sign t.band t.prefixValues t.budget := by
  obtain ⟨H, K, nonnegative, names, baseline, _, transitions⟩ :=
    frameJointRawTransitions_with_terminal_tail A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed G hG hside
  exact ⟨H, K, nonnegative, names, baseline, transitions⟩

#print axioms frameJointRawTransitions_with_terminal_tail

end Hilbert16.FramePolynomial
