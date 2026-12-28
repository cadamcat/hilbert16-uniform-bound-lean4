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
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.NumericalSourceCut
import Hilbert16.ExponentialMonomial.MonomialEstimates
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundChildWeights
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundTransitionJets
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointBackgroundChildren
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
/-!
# Canonical background transitions from joint frame estimates

Source: 04-calculus.tex:101–109,141–158,288–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Hilbert16.CleanRoom

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

variable (A : PacketTuple C s) (p : PacketPolynomial s)
  (R X O : PacketRequest m n k b)
  (hsrc : (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines X)
  (hbg : (frameBackgroundSourceRequest C
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))).Refines X)
  (hXO : X.Refines O) (hRO : R.Refines O) {ι : Type}
  (T : ControlledPacketTests F b O ι) {u : ℕ} (Z : Fin u → FrameAtom C)
  (seed : ∀ e i, PacketEvaluation (Z e).core
    ((T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl).test i))
  (B : FrameEstimates (T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl) u Z seed
    (fun _ _ _ _ => True))
  (c₀ : Fin u) (hc₀ : (Z c₀).core = C)
  (inp : Fin s → Fin u) (hinp : ∀ e, (Z (inp e)).core = A.core e)
  (hseed : ∀ x i sign j, (seed x i).lift sign j = (seed c₀ i).lift sign j)
  (G₀ : PacketRequest m n k b → ℝ) (hG₀ : B.growthBound c₀ = G₀)

local notation "Src" => polyOrdinarySourceRequest A p (polyTransitionClosure A p R)
local notation "Bg" => frameBackgroundSourceRequest C Src
local notation "Tin" => T.weaken (PacketRequest.frameOverlay_refines_right hXO) rfl
local notation "Tout" => T.weaken (PacketRequest.frameOverlay_refines_right hRO) rfl
local notation "Ctx" => frameJointContext B c₀ hc₀
local notation "Inputs" => frameJointInputs A B inp hinp
local notation "Bands" => frameJointInputBands A B c₀ hc₀ inp hinp hseed
local notation "Output" => frameRawOutput A p R X O hsrc hXO hRO T Ctx Inputs Bands

include hbg hG₀ in
/-- All actual polynomial background transitions use the canonical source truncations. -/
theorem frameJointBackgroundTransitions_with_terminal_tail
    (hside : 4 * (|G₀ Bg| + 1) / frameBackgroundMargin C Src ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ T.threshold.comparisons, e.1 = v.1) ∧
      (∀ i x, H.Ready (T.test i).path x → B.commonThreshold.Ready (T.test i).path x) ∧
      (m = 1 → PaidByNumericalTail T B.commonThreshold H) ∧
      ∃ U : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
        (_ht : t ∈ R.transitions) (_matchAt : t.Matches sign j 0), UniformBackgroundTransition Tout Output
          l sign j t.budget H K,
        ∀ l sign j t ht matchAt, (U l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree
            sign j 0 t.budget := by
  classical
  obtain ⟨H, D, hD, hprov, rcommon, terminal, hchildren⟩ :=
    frameJointBackgroundChildren_with_terminal_tail Src X O hbg hXO T Z seed B c₀ hc₀ G₀ hG₀ hside
  obtain ⟨N, hN, hfinite⟩ := frameBackgroundChild_finite_bounds (C := C) Src 0 0
  let Bctx := boundsCastCore hc₀ (B.bounds c₀)
  have hRS : R.Refines Src := (polyTransitionClosure_refines A p R).trans
    (polyOrdinarySourceRequest_refines A p (polyTransitionClosure A p R))
  have hRX : R.Refines (X.frameOverlay O) := frameOverlay_refines_left (hRS.trans hsrc) hXO
  have htSrc (t : TransitionRequest m) (ht : t ∈ R.transitions) : t ∈ (Src).transitions :=
    hRS.2.2.2.2.2.2.1 t ht
  have htX (t : TransitionRequest m) (ht : t ∈ R.transitions) :
      t ∈ (X.frameOverlay O).transitions := hRX.2.2.2.2.2.2.1 t ht
  let Old (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
      (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0) :=
    Bctx.background_transition l sign j t (htX t ht) matchAt
  have rctx (i : ι) (x : ℝ) (hr : H.Ready (T.test i).path x) :
      Bctx.threshold.Ready (T.test i).path x := by
    rw [boundsCastCore_threshold]
    exact B.bounds_ready c₀ i x (rcommon i x hr)
  have childDomain (i : ι) (l : Fin m) (sign : Bool) (j : Fin m)
      (t : TransitionRequest m) (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0) (a : ℝ)
      (ha : a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms) :
      ((T.test i).weaken (PacketRequest.frameOverlay_refines_right hRO)).admittedRegion
        H sign j .fringe ⊆
        (Output i).backgroundRawDomain l sign (PacketLabel.child j 0 a) := by
    intro z hz
    exact frameBackgroundSourceRequest_child_domain C Src (frameOverlay_refines_left hbg hXO)
      (Ctx i) l sign j t (htSrc t ht) matchAt a ha hz.1
      (Bctx.coverage i z ⟨hz.2.1,rctx i _ hz.2.2⟩)
  let K := Bctx.constant + N * D
  have hK : 0 ≤ K := add_nonneg Bctx.constant_positive.le
    (mul_nonneg (zero_le_one.trans hN) (zero_le_one.trans hD))
  let U (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
      (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0) : UniformBackgroundTransition Tout Output l sign j t.budget H K :=
    { truncation := sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree
        sign j 0 t.budget
      cutoff_positive := sourcePrefixTruncation_positive _ _ _ _ _
      truncation_terms := fun a ha =>
        ((sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree
          sign j 0 t.budget).exact_terms a).mp ha |>.2
      evaluation := fun i => frameBackgroundTransitionFormulaEvaluation (Output i) l sign j
        (sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree
          sign j 0 t.budget).terms (fun _ hz => hz.1) (childDomain i l sign j t ht matchAt)
      estimate := by
        intro i word hw z point
        obtain ⟨hz, time⟩ := point
        change word ∈ R.derivatives at hw
        change ‖frameBackgroundRemainderJet (Ctx i) l sign j
          (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms word z‖ ≤
          K * Real.exp (-t.budget *
            (((T.test i).geometry.determination sign j).scale j z).re)
        have hextra : ∀ a ∈
            (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms \
              (Old l sign j t ht matchAt).truncation.terms,
            ‖((wordSplits word).map fun uv => transitionWeightJet (Ctx i) sign j a uv.1 z *
              ((Ctx i).backgroundRaw l sign (PacketLabel.child j 0 a)).jet uv.2 z).sum‖ ≤
              D * Real.exp (-t.budget *
                (((T.test i).geometry.determination sign j).scale j z).re) := by
          intro a ha
          have habove := (frameBackgroundMargin_added Src l sign j t (htSrc t ht)
            (Old l sign j t ht matchAt).truncation (Old l sign j t ht matchAt).cutoff_positive a ha).2.1
          exact hchildren l sign j t (htSrc t ht) matchAt a (Finset.mem_sdiff.mp ha).1 habove
            i word (hRS.2.2.1 hw) z
              ((T.test i).weaken_fringe_subset (PacketRequest.frameOverlay_refines_right hRO) hz) time
        have hestimate := frameUniformBackground_source_estimate (Old l sign j t ht matchAt)
          i word (hRX.2.2.1 hw) z hz ⟨time.1,rctx i z.re time.2⟩ hextra
        have hcard : (((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0
            t.budget).terms \ (Old l sign j t ht matchAt).truncation.terms).card : ℝ) ≤ N := by
          exact (show (((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0
            t.budget).terms \ (Old l sign j t ht matchAt).truncation.terms).card : ℝ) ≤
              ((sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0
                t.budget).terms.card : ℝ) from by
            exact_mod_cast Finset.card_le_card Finset.sdiff_subset).trans
              (hfinite l sign j t (htSrc t ht)).1
        exact hestimate.trans (mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hD)))
          (Real.exp_nonneg _))
      zero_child := by
        intro i hj word hw z hz
        change ((Ctx i).backgroundRaw l sign (PacketLabel.child j 0 0)).jet word z =
          ((Ctx i).background sign ⟨j.val + 1, hj⟩ l).jet word z
        exact (Old l sign j t ht matchAt).zero_child i hj word (hRX.2.2.1 hw) z ⟨hz.1,hz.2.1,rctx i _ hz.2.2⟩ }
  exact ⟨H, K, hK, hprov, rcommon, terminal, U, fun _ _ _ _ _ _ => rfl⟩

include hbg hG₀ in
/-- The polynomial background transitions retain their canonical truncations. -/
theorem frameJointBackgroundTransitions
    (hside : 4 * (|G₀ Bg| + 1) / frameBackgroundMargin C Src ≤
      (X.frameOverlay O).minimumSideWeight) :
    ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ v ∈ T.threshold.comparisons, e.1 = v.1) ∧
      (∀ i x, H.Ready (T.test i).path x → B.commonThreshold.Ready (T.test i).path x) ∧
      ∃ U : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
        (_ht : t ∈ R.transitions) (_matchAt : t.Matches sign j 0), UniformBackgroundTransition Tout Output
          l sign j t.budget H K,
        ∀ l sign j t ht matchAt, (U l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree
            sign j 0 t.budget := by
  obtain ⟨H, K, hK, hprov, ready, _, truncations⟩ :=
    frameJointBackgroundTransitions_with_terminal_tail A p R X O hsrc hbg hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed G₀ hG₀ hside
  exact ⟨H, K, hK, hprov, ready, truncations⟩

#print axioms frameJointBackgroundTransitions_with_terminal_tail

end Hilbert16.FramePolynomial
