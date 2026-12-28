import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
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
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CompleteSourceData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.CoreTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Evaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointBackgroundTransitions
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointInputData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.JointRawTransitions
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.NumericalCompleteSources
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.PreparationData
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.RawEvaluation
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.SourceChildGrowth
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.ThresholdSources
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.SourceRequirements
/-! # Quantitative preparation from numerical polynomial sources

Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.CleanRoom Hilbert16.CleanRoom.JointGrowth Set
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

private theorem growthStrengthen {R L : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (T.test i)}
    {H H' : RateThreshold m} {K K' : ℝ}
    (h : PacketLabelGrowthAt T E L H K)
    (hr : ∀ i x, H'.Ready (T.test i).path x → H.Ready (T.test i).path x)
    (hK : K ≤ K') : PacketLabelGrowthAt T E L H' K' := by
  have time (i : ι) (x : ℝ) (hx : (T.test i).InWindow H' x) :
      (T.test i).InWindow H x := ⟨hx.1,hr i x hx.2⟩
  have side (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((T.test i).geometry.room sign j).domain) :=
    mul_le_mul_of_nonneg_right hK ((T.test i).geometry.scale_re_positive le_rfl hz).le
  have full (i : ι) (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ ((T.test i).geometry.room sign j).domain) :=
    add_le_add (side i sign j z hz) (mul_le_mul_of_nonneg_right hK
      ((T.test i).path.enteringExceptional_nonnegative j))
  exact {
    raw_growth := fun i s j α w hw z hz =>
      (h.raw_growth i s j α w hw z ⟨⟨hz.1.1,time i _ hz.1.2⟩,hz.2⟩).trans
        (full i s j z hz.1.1.1)
    side_growth := fun i s j α w hw z hz use =>
      (h.side_growth i s j α w hw z ⟨hz.1,time i _ hz.2⟩ use).trans (side i s j z hz.1.1)
    background_raw_growth := fun i s j α l hα w hw z hz ht use =>
      (h.background_raw_growth i s j α l hα w hw z hz (time i _ ht) use).trans (full i s j z hz.1)
    background_raw_side := fun i s j α l hα w hw z hz ht use =>
      (h.background_raw_side i s j α l hα w hw z hz (time i _ ht) use).trans (side i s j z hz.1) }

private theorem columnStrengthen {R : PacketRequest m n k b} {T : PacketTest F n b R}
    {E : PacketEvaluation C T} {H H' : RateThreshold m} {K K' v : ℝ}
    (h : SafeColumn E H K v) (hr : ∀ x, H'.Ready T.path x → H.Ready T.path x)
    (hK : K ≤ K') : SafeColumn E H' K' v := by
  have time (x : ℝ) (hx : T.InWindow H' x) : T.InWindow H x := ⟨hx.1,hr x hx.2⟩
  have increase (sign : Bool) (j : Fin m) (z : ℂ)
      (hz : z ∈ (T.geometry.room sign j).domain) :=
    mul_le_mul_of_nonneg_right hK (T.geometry.scale_re_positive le_rfl hz).le
  exact {
    growth := fun s j α w hw z hz hv ht use =>
      (h.growth s j α w hw z hz hv (time _ ht) use).trans (increase s j z hz.1)
    entering := fun s j hj α small w hw z collar hz ht use win =>
      (h.entering s j hj α small w hw z collar hz (time _ ht) use win).trans (increase s j z hz)
    background_growth := fun s j α l hα w hw z hz hv ht use =>
      (h.background_growth s j α l hα w hw z hz hv (time _ ht) use).trans (increase s j z hz.1)
    background_entering := fun s j hj α l hα small w hw z collar hz ht use win =>
      (h.background_entering s j hj α l hα small w hw z collar hz (time _ ht) use win).trans
        (increase s j z hz) }

/-- Canonical raw remainders paid numerically on the actual prepared family.
Source: 04-calculus.tex:46–77,245–313. -/
def FrameRawTransitionTail : Prop :=
  ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
    (∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
    (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
    PaidByNumericalTail T B.commonThreshold H ∧
    ∃ U : ∀ (t : TransitionRequest m) (_ : t ∈ R.transitions),
      UniformTransition OutTests Output t H K,
      ∀ t ht, (U t ht).truncation = sourcePrefixTruncation (framePolyCore A p).tree
        t.sign t.band t.prefixValues t.budget

/-- Canonical background remainders paid numerically on the actual prepared family.
Source: 04-calculus.tex:46–77,141–158,288–313. -/
def FrameBackgroundTransitionTail : Prop :=
  ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
    (∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
    (∀ i v, H.Ready (T.test i).path v → B.commonThreshold.Ready (T.test i).path v) ∧
    PaidByNumericalTail T B.commonThreshold H ∧
    ∃ U : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
      (_ : t ∈ R.transitions) (_ : t.Matches sign j 0),
      UniformBackgroundTransition OutTests Output l sign j t.budget H K,
      ∀ l sign j t ht matchAt, (U l sign j t ht matchAt).truncation =
        sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget

local notation "RawTail" => FrameRawTransitionTail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
local notation "BgTail" => FrameBackgroundTransitionTail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed

/-- With no requested transitions, the old common threshold pays both empty
transition inventories. Source: 04-calculus.tex:46–77,245–313. -/
theorem frameTransitionTails_of_no_transitions (empty : R.transitions = []) : RawTail ∧ BgTail := by
  have none (t : TransitionRequest m) (ht : t ∈ R.transitions) : False := by simpa [empty] using ht
  have paid : PaidByNumericalTail T B.commonThreshold B.commonThreshold :=
    ⟨⟨[]⟩, fun _ h => by simp at h, fun _ _ baseline _ => baseline⟩
  refine ⟨⟨B.commonThreshold, 0, le_rfl, B.common_threshold_expressions, fun _ _ h => h, paid, ?_⟩,
    ⟨B.commonThreshold, 0, le_rfl, B.common_threshold_expressions, fun _ _ h => h, paid, ?_⟩⟩
  · exact ⟨fun t ht => (none t ht).elim, fun t ht => (none t ht).elim⟩
  · exact ⟨fun _ _ _ t ht => (none t ht).elim, fun _ _ _ t ht => (none t ht).elim⟩

/-- All canonical raw transitions in one band have a numerical threshold
once the original joint bounds are ready.
Source: 04-calculus.tex:46–77,245–313. -/
theorem frameRawTransitionTail_of_single_band (oneBand : m = 1)
    (G : Fin s → PacketRequest m n k b → ℝ) (hG : ∀ e, B.growthBound (inp e) = G e)
    (hside : 4 * (frameSourceChildGrowth A p R
      (∑ e : Fin s, |G e (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight) : RawTail := by
  obtain ⟨H, K, nonnegative, names, baseline, paid, transitions⟩ :=
    frameJointRawTransitions_with_terminal_tail A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed G hG hside
  exact ⟨H, K, nonnegative, names, baseline, paid oneBand, transitions⟩

/-- All canonical background transitions in one band have a numerical
threshold once the context's own bounds are ready.
Source: 04-calculus.tex:46–77,141–158,288–313. -/
theorem frameBackgroundTransitionTail_of_single_band (oneBand : m = 1)
    (hbg : (frameBackgroundSourceRequest C
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))).Refines X)
    (G₀ : PacketRequest m n k b → ℝ) (hG₀ : B.growthBound c₀ = G₀)
    (hbgside : 4 * (|G₀ (frameBackgroundSourceRequest C
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)))| + 1) /
      frameBackgroundMargin C (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) ≤
        (X.frameOverlay O).minimumSideWeight) : BgTail := by
  obtain ⟨H, K, nonnegative, names, baseline, paid, transitions⟩ :=
    frameJointBackgroundTransitions_with_terminal_tail A p R X O hsrc hbg hXO hRO T
      Z seed B c₀ hc₀ inp hinp hseed G₀ hG₀ hbgside
  exact ⟨H, K, nonnegative, names, baseline, paid oneBand, transitions⟩

/- Choose the retained numerical complete-source witness once.
Combine its threshold with the fixed growth, raw-transition and
background-transition thresholds by list append; take the maximum
of their constants and the context constant. Strengthen the SAME
source contract and preserve both canonical truncations. -/
/-- Joint estimates and canonical background transitions yield compatible quantitative data without changing
actual source precisions or either canonical truncation. The background transitions read the context alone, which may
have further demands of its own.
Source: 03-separation.tex:149–204; 04-calculus.tex:141–158,245–313,407–429. -/
theorem frameNumericalJointPreparation_of_backgrounds
    (given : ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
      ∃ U : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
        (_ : t ∈ R.transitions) (_ : t.Matches sign j 0),
        UniformBackgroundTransition OutTests Output l sign j t.budget H K,
        ∀ l sign j t ht matchAt, (U l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget)
    (G : Fin s → PacketRequest m n k b → ℝ) (hG : ∀ e, B.growthBound (inp e) = G e)
    (hside : 4 * (frameSourceChildGrowth A p R
      (∑ e : Fin s, |G e (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight) :
    ∃ P : FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed,
      (FrameRatePairLosses B → RawTail → BgTail → PaidByNumericalTail T B.commonThreshold P.threshold) := by
  obtain ⟨w, lam, reserve, hw, hlam, hlam1, hres, hres1, hdom, hresB, hroom,
    HS, c, _, hprovS, rS, payS, DS, hroomD⟩ :=
    frameNumericalJointSourceContract_retained_with_tail A p R X O hsrc hXO hRO T Z seed B
      c₀ hc₀ inp hinp hseed
  obtain ⟨HG, KG, hKG, hprovG, _, payG, hgrowth, hcols⟩ :=
    frameJointCommonSafeColumns_with_tail A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
  have raw : ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
      (RawTail → PaidByNumericalTail T B.commonThreshold H) ∧
      ∃ U : ∀ (t : TransitionRequest m) (_ : t ∈ R.transitions),
        UniformTransition OutTests Output t H K,
        ∀ t ht, (U t ht).truncation = sourcePrefixTruncation (framePolyCore A p).tree
          t.sign t.band t.prefixValues t.budget := by
    by_cases h : RawTail
    · obtain ⟨H, K, positive, names, _, paid, U, cuts⟩ := h
      exact ⟨H, K, positive, names, fun _ => paid, U, cuts⟩
    · obtain ⟨H, K, positive, names, _, U, cuts⟩ :=
        frameJointRawTransitions A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed G hG hside
      exact ⟨H, K, positive, names, fun actual => (h actual).elim, U, cuts⟩
  obtain ⟨HT, KT, _, hprovT, payT, UT, htruncT⟩ := raw
  have background : ∃ (H : RateThreshold m) (K : ℝ), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ d ∈ T.threshold.comparisons, e.1 = d.1) ∧
      (BgTail → PaidByNumericalTail T B.commonThreshold H) ∧
      ∃ U : ∀ (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
        (_ : t ∈ R.transitions) (_ : t.Matches sign j 0),
        UniformBackgroundTransition OutTests Output l sign j t.budget H K,
        ∀ l sign j t ht matchAt, (U l sign j t ht matchAt).truncation =
          sourcePrefixTruncation ((framePolyCore A p).backgroundAtlas l).tree sign j 0 t.budget := by
    by_cases h : BgTail
    · obtain ⟨H, K, positive, names, _, paid, U, cuts⟩ := h
      exact ⟨H, K, positive, names, fun _ => paid, U, cuts⟩
    · obtain ⟨H, K, positive, names, U, cuts⟩ := given
      exact ⟨H, K, positive, names, fun actual => (h actual).elim, U, cuts⟩
  obtain ⟨HB, KB, _, hprovB, payB, UB, htruncB⟩ := background
  let H : RateThreshold m := ⟨(HS.comparisons ++ HG.comparisons) ++
    (HT.comparisons ++ HB.comparisons)⟩
  have readyS (i : ι) (x : ℝ) (hr : H.Ready (T.test i).path x) : HS.Ready (T.test i).path x :=
    fun e he => hr e (List.mem_append_left _ (List.mem_append_left _ he))
  have readyG (i : ι) (x : ℝ) (hr : H.Ready (T.test i).path x) : HG.Ready (T.test i).path x :=
    fun e he => hr e (List.mem_append_left _ (List.mem_append_right _ he))
  have readyT (i : ι) (x : ℝ) (hr : H.Ready (T.test i).path x) : HT.Ready (T.test i).path x :=
    fun e he => hr e (List.mem_append_right _ (List.mem_append_left _ he))
  have readyB (i : ι) (x : ℝ) (hr : H.Ready (T.test i).path x) : HB.Ready (T.test i).path x :=
    fun e he => hr e (List.mem_append_right _ (List.mem_append_right _ he))
  let K := max DS.prefactorBound (max KG (max KT (max KB (B.bounds c₀).constant)))
  have kS : DS.prefactorBound ≤ K := le_max_left _ _
  have kG : KG ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have kT : KT ≤ K := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have kB : KB ≤ K := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have kCtx : (B.bounds c₀).constant ≤ K := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let D := FrameSourceContract.strengthen (Tout := OutTests) (H' := H) readyS DS
  let trans (t : TransitionRequest m) (ht : t ∈ R.transitions) :
      UniformTransition OutTests Output t H K :=
    { UT t ht with
      evaluation := fun i => ((UT t ht).evaluation i).restrict
        (fun _ hz => ⟨hz.1,hz.2.1,readyT i _ hz.2.2⟩)
      estimate := fun i word hw z hz =>
        ((UT t ht).estimate i word hw z ⟨hz.1,hz.2.1,readyT i _ hz.2.2⟩).trans
          (mul_le_mul_of_nonneg_right kT (Real.exp_nonneg _)) }
  let bgtrans (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
      (ht : t ∈ R.transitions) (matchAt : t.Matches sign j 0) : UniformBackgroundTransition OutTests Output l sign j t.budget H K :=
    { UB l sign j t ht matchAt with
      evaluation := fun i => ((UB l sign j t ht matchAt).evaluation i).restrict
        (fun _ hz => ⟨hz.1,hz.2.1,readyB i _ hz.2.2⟩)
      zero_child := fun i hj word hw z hz =>
        (UB l sign j t ht matchAt).zero_child i hj word hw z ⟨hz.1,hz.2.1,readyB i _ hz.2.2⟩
      estimate := fun i word hw z hz =>
        ((UB l sign j t ht matchAt).estimate i word hw z ⟨hz.1,hz.2.1,readyB i _ hz.2.2⟩).trans
          (mul_le_mul_of_nonneg_right kB (Real.exp_nonneg _)) }
  refine ⟨{
    threshold := H
    constant := K
    constant_positive := DS.prefactorBound_positive.trans_le kS
    threshold_expressions := ?_
    ready_common := fun i x hr => rS i x (readyS i x hr)
    constant_context := kCtx
    w := w
    w_nonnegative := hw
    lam := lam
    lam_positive := hlam
    lam_lt_one := hlam1
    reserve := reserve
    reserve_positive := hres
    reserve_lt_one := hres1
    weight_dominates := hdom
    reserve_dominates := hresB
    original_room := hroom
    c := c
    sources := D
    constant_sources := kS
    source_room := FrameSourceContract.strengthen_join_room (Tout := OutTests)
      readyS DS w reserve hroomD
    growth := growthStrengthen hgrowth readyG kG
    columns := ?_
    transition := trans
    transition_canonical := htruncT
    background_transition := bgtrans
    background_transition_canonical := htruncB }, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · exact hprovS e he
      · exact hprovG e he
    · rcases List.mem_append.mp he with he | he
      · exact hprovT e he
      · exact hprovB e he
  · intro i a hstart hr
    obtain ⟨v, hv, hold, hout⟩ := hcols i a hstart (fun x hx => readyG i x (hr x hx))
    exact ⟨v, hv, hold, columnStrengthen hout (readyG i) kG⟩
  · intro pairs rawTail bgTail
    obtain ⟨cutS, numericS, paidS⟩ := payS pairs
    obtain ⟨cutG, numericG, paidG⟩ := payG
    obtain ⟨cutT, numericT, paidT⟩ := payT rawTail
    obtain ⟨cutB, numericB, paidB⟩ := payB bgTail
    let tail := (RateThreshold.mk ((cutS.comparisons ++ cutG.comparisons) ++
      (cutT.comparisons ++ cutB.comparisons)))
    refine ⟨tail, (numericS.append numericG).append (numericT.append numericB), ?_⟩
    intro i v base cut
    have left := (RateThreshold.ready_append (RateThreshold.mk (cutS.comparisons ++ cutG.comparisons))
      (RateThreshold.mk (cutT.comparisons ++ cutB.comparisons))).mp cut
    obtain ⟨s, g⟩ := (RateThreshold.ready_append cutS cutG).mp left.1
    obtain ⟨t, b⟩ := (RateThreshold.ready_append cutT cutB).mp left.2
    exact (RateThreshold.ready_append (RateThreshold.mk (HS.comparisons ++ HG.comparisons))
      (RateThreshold.mk (HT.comparisons ++ HB.comparisons))).mpr
      ⟨(RateThreshold.ready_append HS HG).mpr ⟨paidS i v base s, paidG i v base g⟩,
        (RateThreshold.ready_append HT HB).mpr ⟨paidT i v base t, paidB i v base b⟩⟩

/-- Joint estimates yield compatible quantitative data without changing actual source
precisions or either canonical truncation.
Source: 03-separation.tex:149–204; 04-calculus.tex:245–313,407–429. -/
theorem frameNumericalJointPreparation_with_tail
    (hbg : (frameBackgroundSourceRequest C
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))).Refines X)
    (G : Fin s → PacketRequest m n k b → ℝ) (hG : ∀ e, B.growthBound (inp e) = G e)
    (G₀ : PacketRequest m n k b → ℝ) (hG₀ : B.growthBound c₀ = G₀)
    (hside : 4 * (frameSourceChildGrowth A p R
      (∑ e : Fin s, |G e (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight)
    (hbgside : 4 * (|G₀ (frameBackgroundSourceRequest C
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)))| + 1) /
      frameBackgroundMargin C (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) ≤
        (X.frameOverlay O).minimumSideWeight) :
    ∃ P : FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed,
      (FrameRatePairLosses B → RawTail → BgTail → PaidByNumericalTail T B.commonThreshold P.threshold) := by
  obtain ⟨H, K, positive, names, _, U, cuts⟩ :=
    frameJointBackgroundTransitions A p R X O hsrc hbg hXO hRO T Z seed B c₀ hc₀ inp hinp hseed G₀ hG₀ hbgside
  exact frameNumericalJointPreparation_of_backgrounds A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed
    ⟨H, K, positive, names, U, cuts⟩ G hG hside

/-- The selected quantitative preparation uses the same canonical truncations
and fixed source precisions. Source: 04-calculus.tex:245–313,407–429. -/
theorem frameNumericalJointPreparation_exists
    (hbg : (frameBackgroundSourceRequest C
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))).Refines X)
    (G : Fin s → PacketRequest m n k b → ℝ) (hG : ∀ e, B.growthBound (inp e) = G e)
    (G₀ : PacketRequest m n k b → ℝ) (hG₀ : B.growthBound c₀ = G₀)
    (hside : 4 * (frameSourceChildGrowth A p R
      (∑ e : Fin s, |G e (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))|) + 1) /
      polySourceMargin A p R ≤ (X.frameOverlay O).minimumSideWeight)
    (hbgside : 4 * (|G₀ (frameBackgroundSourceRequest C
      (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)))| + 1) /
      frameBackgroundMargin C (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)) ≤
        (X.frameOverlay O).minimumSideWeight) :
    Nonempty (FrameJointPreparation A p R X O hsrc hXO hRO T Z seed B c₀ hc₀ inp hinp hseed) := by
  obtain ⟨P, _⟩ := frameNumericalJointPreparation_with_tail A p R X O hsrc hXO hRO T Z seed B
    c₀ hc₀ inp hinp hseed hbg G hG G₀ hG₀ hside hbgside
  exact ⟨P⟩

#print axioms frameTransitionTails_of_no_transitions
#print axioms frameRawTransitionTail_of_single_band
#print axioms frameBackgroundTransitionTail_of_single_band
#print axioms frameNumericalJointPreparation_of_backgrounds
#print axioms frameNumericalJointPreparation_with_tail

end Hilbert16.FramePolynomial
