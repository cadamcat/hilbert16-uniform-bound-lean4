import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-!
# Frame inputs: joint estimates of packets on one frame

Packets on the context's frame (common backgrounds, logarithms, real lift and free domain) with
joint differentiated estimates on the context's controlled families: one re-evaluation of each
input with the same lifts, its growth and bounds, one tuple-wide readiness threshold, the cross
clause for every ordered pair of inputs (the factors of one input at the sources of the other:
`o(U)` at a cutoff source of cost `U`, and at a current join the join clauses, with the
current-level normalization loss paid from the source's reserved join precision), and
simultaneous safe columns. Two request levels: the context's planned requests, and their overlays
with a later preparation.
Source: 03-separation.tex:149–204; 04-calculus.tex:95–127,280–313,407–429.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Filter

/-- A packet on the context's frame: its background atlas, backgrounds, logarithms, real lift
and free domain are literally the context's (as in `PacketTuple`).
Source: 04-calculus.tex:280–313. -/
structure FrameAtom {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : PacketCore Tag F n b) where
  core : PacketCore Tag F n b
  backgroundAtlas_frame : core.backgroundAtlas = C.backgroundAtlas
  background_frame : core.background = C.background
  logarithm_frame : core.logarithm = C.logarithm
  realLift_frame : core.realLift = C.realLift
  freeDomain_frame : core.freeDomain = C.freeDomain

/-- The requested cutoff factors of fixed bounds at a numerical loss level.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–415. -/
def LossFactorsAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (eta c : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) (cost : ℝ) : Prop :=
  NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData
    eta c i sign j z cost

/-- The requested join factors of fixed bounds at a numerical loss level,
retaining the same current-scale coefficient.
Source: 03-separation.tex:187–204; 04-calculus.tex:416–429. -/
def JoinLossFactorsAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)}
    (B : DifferentiatedPacketBounds A E) (eta c w : ℝ)
    (i : ι) (sign : Bool) (j : Fin m) (z : ℂ) : Prop :=
  NumericalJoinLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData
    eta c w i sign j z

/-- Numerical cross losses at an active source of another fixed packet.
The source's own cost and join band are retained.
Source: 03-separation.tex:174–204; 04-calculus.tex:407–429. -/
def CrossLossAt {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C C' : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation C (A.test i)} {E' : ∀ i, PacketEvaluation C' (A.test i)}
    (B : DifferentiatedPacketBounds A E) {B' : UniformPacketBounds A E'}
    (src : PacketSourceIndex B') (H : RateThreshold m) (eta c w : ℝ) : Prop :=
  NumericalCrossLossAt B.toUniformPacketBounds B.fixedSourceLossData src H eta c w

/-- Linear numerical transport between the same fixed input and output
bounds. Its coefficients precede every loss level; current join weights
are retained. Source: 03-separation.tex:174–204; 04-calculus.tex:407–429. -/
def CrossFactorTransport {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C Q : PacketCore Tag F n b} {R R' : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {A' : ControlledPacketTests F b R' ι} {E' : ∀ i, PacketEvaluation Q (A'.test i)}
    (B : DifferentiatedPacketBounds A E) (B' : DifferentiatedPacketBounds A' E') : Prop :=
  NumericalCrossFactorTransport B.toUniformPacketBounds B.fixedSourceLossData
    B'.toUniformPacketBounds B'.fixedSourceLossData

/-- Joint estimates of a finite tuple of frame packets on one controlled family: same-lift
re-evaluations satisfying `Good`, growth and differentiated bounds for each, one tuple-wide
threshold that readies every member's own (high enough to enter the far-out range of the
simultaneous safe columns), the cross clause for every ordered pair `(e, e')` at the sources of
`e'` with a fixed join weight and a numerical cross-loss event on the same source data,
that weight paid from the reserved join precision of every join source of `e'` (the current-level
losses are those of the request's fixed normalizations, `join_precision_room`), and in every ready interval one column safe for all
members at once.
Source: 02-flags.tex:842–877; 03-separation.tex:149–172,174–204;
04-calculus.tex:110–127,291–312,407–429. -/
structure FrameEstimates {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} (T : ControlledPacketTests F b R ι) (s : ℕ)
    (Y : Fin s → FrameAtom C)
    (seed : ∀ e i, PacketEvaluation (Y e).core (T.test i))
    (Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin s),
      PacketEvaluation (Y e).core T → Prop) where
  evaluation : ∀ e i, PacketEvaluation (Y e).core (T.test i)
  same_lifts : ∀ e i sign j, (evaluation e i).lift sign j = (seed e i).lift sign j
  good_evaluation : ∀ e i, Good R (T.test i) e (evaluation e i)
  growthBound : Fin s → PacketRequest m n k b → ℝ
  growth : ∀ e L, L.Refines R →
    PacketLabelGrowth T (fun i => evaluation e i) L (growthBound e L)
  bounds : ∀ e, DifferentiatedPacketBounds T (fun i => evaluation e i)
  commonThreshold : RateThreshold m
  common_threshold_expressions : ∀ e ∈ commonThreshold.comparisons,
    ∃ t ∈ T.threshold.comparisons, e.1 = t.1
  common_comparisons_diverge : ∀ i e, e ∈ commonThreshold.comparisons →
    Tendsto (e.1.eval (T.test i).path) atTop atTop
  bounds_ready : ∀ e i u, commonThreshold.Ready (T.test i).path u →
    (bounds e).threshold.Ready (T.test i).path u
  crossJoinWeight : Fin s → Fin s → ℝ
  crossJoinWeight_nonnegative : ∀ e e', 0 ≤ crossJoinWeight e e'
  cross_loss : ∀ e e',
    FixedCrossLossEvent (bounds e).toUniformPacketBounds (bounds e).fixedSourceLossData
      (bounds e').toUniformPacketBounds (crossJoinWeight e e')
  cross_join_room : ∀ e e' (src : PacketSourceIndex (bounds e').toUniformPacketBounds) j,
    src.term.mechanism.joinIndex = some j →
      crossJoinWeight e e' * (T.test src.member).geometry.constant *
          (T.test src.member).geometry.epsilon j ≤
        (bounds e').joinReserve * (src.term.precision * src.term.costLower)
  /-- One nonnegative join weight dominates every pair's weight and is paid from every source's
  reserve. Source: `03-separation.tex:187–204`; `04-calculus.tex:407–429`. -/
  common_join_room : ∃ w : ℝ, 0 ≤ w ∧ (∀ e e', crossJoinWeight e e' ≤ w) ∧
    ∀ e' (src : PacketSourceIndex (bounds e').toUniformPacketBounds) j,
      src.term.mechanism.joinIndex = some j →
      w * (T.test src.member).geometry.constant * (T.test src.member).geometry.epsilon j ≤
        (bounds e').joinReserve * (src.term.precision * src.term.costLower)
  /-- Common safe columns in every ready interval after the common start of the rooms
  (as `UniformPacketBounds.safe_columns`). Source: 02-flags.tex:852–858;
  03-separation.tex:149–172. -/
  common_safe_columns : ∀ i a, (T.test i).geometry.commonStart < a →
    (∀ u, u ∈ Set.Icc a (a + R.safeIntervalLength) →
      commonThreshold.Ready (T.test i).path u) →
    ∃ u ∈ Set.Icc a (a + R.safeIntervalLength),
      ∀ e, SafeColumn (evaluation e i) (bounds e).threshold (bounds e).constant u

/-- Joint frame estimates on every controlled family of a planned request of the context that
covers the plan's comparisons, from seed evaluations satisfying `Good`.
Source: 04-calculus.tex:110–127. -/
def PlannedFrameEstimates {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (D : PacketData C)
    (s : ℕ) (Y : Fin s → FrameAtom C)
    (Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin s),
      PacketEvaluation (Y e).core T → Prop) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (T : ControlledPacketTests F b (D.plan R).working ι)
    (seed : ∀ e i, PacketEvaluation (Y e).core (T.test i)),
    T.Covers (D.plan R).comparisons →
    (∀ e i, Good (D.plan R).working (T.test i) e (seed e i)) →
    Nonempty (FrameEstimates T s Y seed Good)

/-- A subtuple (or any reindexing) of a jointly estimated tuple is jointly estimated, with the
same common threshold and columns, pair weights and numerical cross-loss events. -/
def FrameEstimates.reindex {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {ι : Type} {T : ControlledPacketTests F b R ι} {s t : ℕ}
    {Y : Fin s → FrameAtom C}
    {seed : ∀ e i, PacketEvaluation (Y e).core (T.test i)}
    {Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin s),
      PacketEvaluation (Y e).core T → Prop}
    (B : FrameEstimates T s Y seed Good) (index : Fin t → Fin s) :
    FrameEstimates T t (fun e => Y (index e)) (fun e i => seed (index e) i)
      (fun R T e E => Good R T (index e) E) where
  evaluation := fun e i => B.evaluation (index e) i
  same_lifts := fun e i sign j => B.same_lifts (index e) i sign j
  good_evaluation := fun e i => B.good_evaluation (index e) i
  growthBound := fun e L => B.growthBound (index e) L
  growth := fun e L hL => B.growth (index e) L hL
  bounds := fun e => B.bounds (index e)
  commonThreshold := B.commonThreshold
  common_threshold_expressions := B.common_threshold_expressions
  common_comparisons_diverge := fun i e he => B.common_comparisons_diverge i e he
  bounds_ready := fun e i u hu => B.bounds_ready (index e) i u hu
  crossJoinWeight := fun e e' => B.crossJoinWeight (index e) (index e')
  crossJoinWeight_nonnegative := fun e e' => B.crossJoinWeight_nonnegative (index e) (index e')
  cross_loss := fun e e' => B.cross_loss (index e) (index e')
  cross_join_room := fun e e' src j hj => B.cross_join_room (index e) (index e') src j hj
  common_join_room := by
    obtain ⟨w, hw, hdom, hroom⟩ := B.common_join_room
    exact ⟨w, hw, fun e e' => hdom (index e) (index e'),
      fun e' src j hj => hroom (index e') src j hj⟩
  common_safe_columns := by
    intro i a hstart hready
    obtain ⟨u, hu, hsafe⟩ := B.common_safe_columns i a hstart hready
    exact ⟨u, hu, fun e => hsafe (index e)⟩

/-- Joint frame estimates at overlay requests: for a planned context request `O` refining the
preparation of `R'`, on every controlled family of `O`, weakened to `R'.frameOverlay O`.
Source: 04-calculus.tex:95–127,280–313. -/
def PlannedOverlayFrameEstimates {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (s : ℕ) (Y : Fin s → FrameAtom C)
    (Good : ∀ (R : PacketRequest m n k b) (T : PacketTest F n b R) (e : Fin s),
      PacketEvaluation (Y e).core T → Prop) : Prop :=
  ∀ (R' O : PacketRequest m n k b) (hPO : (prepare R').Refines O),
    (∃ R₀, O = (D.plan R₀).working) →
    ∀ (ι : Type) (A : ControlledPacketTests F b O ι)
      (E₀ : ∀ e i, PacketEvaluation (Y e).core (A.test i)),
      (∀ e i, Good O (A.test i) e (E₀ e i)) →
      Nonempty (FrameEstimates
          (A.weaken
            (PacketRequest.frameOverlay_refines_right ((refines R').trans hPO)) rfl)
          s Y
          (fun e i => (E₀ e i).weaken
            (PacketRequest.frameOverlay_refines_right ((refines R').trans hPO)))
          (fun R T e E => Good R T e E))

end Hilbert16.Blueprint
