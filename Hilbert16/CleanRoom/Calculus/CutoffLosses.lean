import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.DefectSources
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.GraphFactorRegions
import Hilbert16.CleanRoom.Calculus.NormalizationGrowth
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.RequestRooms.AngularRooms
/-! # Losses at cutoff sources from growth alone

When all sources of a scalar are cutoffs, with costs at least those of the admitted cutoffs of their band, the losses of
every scalar on the same family follow from its growth: far out the scales of all rooms and the exceptional constants are small
against the costs, and the normalizations are exponentials of the scales. No formula of the scalar is used.
Source: `03-separation.tex:174–205`; `04-calculus.tex:46–77,115–122,407–489`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {ι : Type}

/-- All sources are cutoffs which their band admits, with costs at least as large. Source: `03-separation.tex:174–205`. -/
def CutoffOnly {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {A : ControlledPacketTests F b R ι}
    {E : ∀ i, PacketEvaluation K (A.test i)} (U : UniformPacketBounds A E) : Prop :=
  ∀ src : PacketSourceIndex U, src.term.mechanism.joinIndex = none ∧ ∃ r node, Admissible F src.band r node ∧
    ∀ z, cutoffCost ((A.test src.member).geometry.determination src.sign src.band) r node z ≤ src.term.cost z

/-- The requested terminal coefficients are bounded at the points of the rooms. Source: `04-calculus.tex:95–109,407–415`. -/
def TerminalBounded {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {A : ControlledPacketTests F b R ι}
    (E : ∀ i, PacketEvaluation K (A.test i)) (M : ℝ) : Prop :=
  ∀ i sign (α : PacketLabel m), α.1.val = m → R.RequestedMainLabel sign α → ∀ sign' j' z,
    z ∈ ((A.test i).geometry.room sign' j').domain → z ∈ (E i).domain sign α → ∀ w ∈ R.derivatives,
      ‖((E i).raw sign α).jet w z‖ ≤ M

/-- All derivatives of the retained backgrounds, up to the longest requested word, are bounded on the bands.
Source: `04-calculus.tex:95–109,141–158`. -/
def BackgroundsBounded {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {A : ControlledPacketTests F b R ι}
    (E : ∀ i, PacketEvaluation K (A.test i)) (H : RateThreshold m) (M : ℝ) : Prop :=
  ∀ i sign (j : Fin m) l z, z ∈ ((A.test i).geometry.room sign j).belowSide → H.Ready (A.test i).path z.re →
    ∀ w : List (ComplexDerivativeSlot (n + k)), w.length ≤ R.derivatives.sup List.length → ‖((E i).background sign j l).jet w z‖ ≤ M

theorem logPlusNorm_le_abs {v : ℂ} {M : ℝ} (h : ‖v‖ ≤ M) : logPlusNorm v ≤ |M| :=
  (Real.log_le_iff_le_exp (zero_lt_one.trans_le (le_max_left _ _))).mpr
    (max_le (Real.one_le_exp (abs_nonneg _)) (h.trans ((le_abs_self M).trans
      ((lt_add_one _).le.trans (Real.add_one_le_exp _)))))

variable {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder)

include rooms order

/-- Beyond one level, every factor of a scalar with uniform growth is small against the cost of every admitted cutoff.
Source: `03-separation.tex:174–205`; `04-calculus.tex:46–77,407–429`. -/
theorem exists_factor_losses {S : PacketRequest m n k b} {K : PacketCore Tag F n b}
    {E : ∀ i, PacketEvaluation K ((A.withItems S).test i)} (U : UniformPacketBounds (A.withItems S) E)
    (D : FixedSourceLossData (A.withItems S) E U) {M : ℝ} (terminal : TerminalBounded E M) {B₀ : ℝ}
    (backs : BackgroundsBounded E U.threshold B₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ L, 0 ≤ c₀ ∧ ∀ i sign (j r : Fin m) node z, Admissible F j r node → z ∈ ((A.test i).geometry.room sign j).belowSide →
      Far (A.test i).path L z.re → U.threshold.Ready (A.test i).path z.re → ∀ cost,
        cutoffCost ((A.test i).geometry.determination sign j) r node z ≤ cost →
          NumericalLossFactorsAt U D ε c₀ i sign j z cost := by
  classical
  let Q := S.normalizations
  let N := S.derivatives.sup List.length
  let X : ℝ := ∑ r ∈ Q, ∑ l, |r.exponent l|
  have exponent (r : NormalizationRequest m) (hr : r ∈ Q) (l : Fin m) : |r.exponent l| ≤ X :=
    (Finset.single_le_sum (f := fun l => |r.exponent l|) (fun _ _ => abs_nonneg _) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun r : NormalizationRequest m => ∑ l, |r.exponent l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hr)
  obtain ⟨G, G0, norms⟩ := exists_normalization_growth (Tag := Tag) F n N (max X B₀)
  have U0 := U.constant_positive
  let P := 2 * U.constant + G + 1
  have P0 : 0 < P := by positivity
  have hδ : 0 < ε / P := div_pos hε P0
  obtain ⟨L₁, scales⟩ := exists_scale_loss A rooms order hδ
  obtain ⟨L₂, C, C0, exceptional⟩ := exists_exceptional_loss A rooms order hδ
  let c₀ := U.constant * (1 + C) + 2 * G + |M| + |B₀|
  have c0 : 0 ≤ c₀ := by positivity
  refine ⟨c₀, max L₁ L₂, c0, fun i sign j r node z h below far ready cost le => ?_⟩
  let T := A.test i
  let base := cutoffCost (T.geometry.determination sign j) r node z
  have base0 : 0 ≤ base := cutoffCost_nonneg T.geometry below.1 r h.cosine
  have cost0 : 0 ≤ cost := base0.trans le
  have cut : T.workingAnchor - R.backstep ≤ z.re := T.cut_le_re_of_mem_room below.1
  have window : (T.withItems S).InWindow U.threshold z.re := ⟨cut, ready⟩
  have δcost : ε / P * base ≤ ε / P * cost := mul_le_mul_of_nonneg_left le hδ.le
  have δ0 : 0 ≤ ε / P * cost := mul_nonneg hδ.le cost0
  have total : (2 * U.constant + G + 1) * (ε / P * cost) = ε * cost := by
    change P * (ε / P * cost) = ε * cost
    field_simp
  have scale := scales r h.dependent i sign j z h.earlier h.children below.1 (far.mono (le_max_left _ _)) node h.cosine
  have plus (v : ℂ) : 0 ≤ logPlusNorm v := Real.log_nonneg (le_max_left _ _)
  have own (sign' : Bool) (j' : Fin m) (hz : z ∈ (T.geometry.room sign' j').domain) :
      U.constant * ((T.geometry.determination sign' j').scale j' z).re ≤ U.constant * (ε / P * cost + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ U0.le
    have := scale sign' j' j' le_rfl hz
    linarith [le_abs_self ((T.geometry.determination sign' j').scale j' z).re, plus ((T.geometry.determination sign' j').scale j' z)]
  have enter (sign' : Bool) (j' : Fin m) (hz : z ∈ (T.geometry.room sign' j').belowSide)
      (out : z ∉ (T.geometry.room sign' j').fringe) :
      U.constant * T.path.enteringExceptional j' ≤ U.constant * (ε / P * cost + C) := by
    refine mul_le_mul_of_nonneg_left ?_ U0.le
    exact (exceptional i sign j r node z h below.1 (far.mono (le_max_right _ _)) sign' j' hz out).trans (by linarith)
  have pay {x : ℝ} (hx : x ≤ U.constant * (ε / P * cost + 1) + U.constant * (ε / P * cost + C)) : x ≤ ε * cost + c₀ := by
    refine hx.trans ?_
    rw [← total]
    have := mul_nonneg G0 δ0
    dsimp only [c₀]
    nlinarith [abs_nonneg M, abs_nonneg B₀]
  have pay' {x : ℝ} (hx : x ≤ U.constant * (ε / P * cost + 1)) : x ≤ ε * cost + c₀ :=
    pay (hx.trans (le_add_of_nonneg_right (mul_nonneg U0.le (by linarith))))
  have fixed {x : ℝ} (hx : x ≤ |M| ∨ x ≤ |B₀|) : x ≤ ε * cost + c₀ := by
    have p1 := mul_nonneg hε.le cost0
    have p2 : 0 ≤ U.constant * (1 + C) := by positivity
    dsimp only [c₀]
    rcases hx with hx | hx <;> linarith [abs_nonneg M, abs_nonneg B₀]
  refine ⟨fun sign' α demand w hw inside => ?_, fun sign' j' α l asked w hw demand inside => ?_, fun l w hw => ?_,
    fun q hq band w hw => ?_⟩
  · obtain ⟨p, α⟩ := α
    revert α
    refine Fin.lastCases (fun α demand inside => ?_) (fun j' α demand inside => ?_) p
    · rw [PacketEvaluation.lossDomain_last] at inside
      exact fixed (Or.inl (logPlusNorm_le_abs (terminal i sign' ⟨Fin.last m, α⟩ rfl
        (PacketTest.MainLossDemandAt.requestedMainLabel demand) sign j z below.1 inside w hw)))
    · rw [PacketEvaluation.lossDomain_castSucc] at inside
      have main : ((A.withItems S).test i).MainDemandAt S sign' ⟨j'.castSucc, α⟩ z :=
        demand.resolve_right fun h => absurd h.1 (by have := j'.isLt; simp only [Fin.val_castSucc]; omega)
      by_cases fringe : z ∈ (T.geometry.room sign' j').fringe
      · exact pay' ((U.side_growth i sign' j' α w hw z ⟨fringe, window⟩ main).trans (own sign' j' inside.1.1))
      · exact pay ((U.raw_growth i sign' j' α w hw z ⟨⟨inside.1, window⟩, main⟩).trans
          (add_le_add (own sign' j' inside.1.1) (enter sign' j' inside.1 fringe)))
  · have low : z ∈ (T.geometry.room sign' j').belowSide := backgroundDemandBelowSide (T := (A.withItems S).test i) demand
    by_cases fringe : z ∈ (T.geometry.room sign' j').fringe
    · exact pay' ((U.background_raw_side i sign' j' α l asked w hw z fringe window demand).trans (own sign' j' low.1))
    · exact pay ((U.background_raw_growth i sign' j' α l asked w hw z low window demand).trans
        (add_le_add (own sign' j' low.1) (enter sign' j' low fringe)))
  · exact fixed (Or.inr (logPlusNorm_le_abs (backs i sign j l z below ready w (Finset.le_sup (f := List.length) hw))))
  · have room : z ∈ (((A.withItems S).test i).geometry.room sign q.band).domain := band.symm ▸ below.1
    have low : z ∈ (((A.withItems S).test i).geometry.room sign q.band).belowSide := band.symm ▸ below
    have bound := norms K ((A.withItems S).test i) (E i) sign q (D.normalization i sign q hq) z room room
      (fun l => (exponent q hq l).trans (le_max_left _ _)) (fun l _ w' hw' => (backs i sign q.band l z low ready w' hw').trans (le_max_right _ _)) (ε / P * cost + 1) (by linarith)
      (fun l hl => (scale sign q.band l hl room).trans (by linarith)) w (Finset.le_sup (f := List.length) hw)
    refine bound.trans ?_
    rw [← total]
    have p2 : 0 ≤ U.constant * (1 + C) := by positivity
    have p3 := mul_nonneg U0.le δ0
    dsimp only [c₀]
    nlinarith [abs_nonneg M, abs_nonneg B₀]

/-- The losses of a scalar at the sources of another one on the same family, when these are cutoffs.
Source: `03-separation.tex:174–205`; `04-calculus.tex:46–77,407–429`. -/
theorem exists_cross_losses {S S' : PacketRequest m n k b} {K K' : PacketCore Tag F n b}
    {E : ∀ i, PacketEvaluation K ((A.withItems S).test i)} {E' : ∀ i, PacketEvaluation K' ((A.withItems S').test i)}
    (B : DifferentiatedPacketBounds (A.withItems S) E) (B' : DifferentiatedPacketBounds (A.withItems S') E')
    {M : ℝ} (terminal : TerminalBounded E M) {B₀ : ℝ} (backs : BackgroundsBounded E B.threshold B₀)
    (cutoffs : CutoffOnly B'.toUniformPacketBounds) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ L, 0 ≤ c₀ ∧ ∀ c w (H : RateThreshold m), c₀ ≤ c →
      (∀ i u, H.Ready (A.test i).path u → B.threshold.Ready (A.test i).path u ∧ Far (A.test i).path L u) →
      ∀ src : PacketSourceIndex B'.toUniformPacketBounds, CrossLossBetween B B' src H ε c w := by
  obtain ⟨c₀, L, c0, losses⟩ := exists_factor_losses A rooms order B.toUniformPacketBounds B.fixedSourceLossData terminal backs hε
  refine ⟨c₀, L, c0, fun c w H le late src => ⟨fun _ z hz ready => ?_, fun j hj => ?_⟩⟩
  · obtain ⟨_, r, node, admitted, cost⟩ := cutoffs src
    obtain ⟨h1, h2, h3, h4⟩ := losses src.member src.sign src.band r node z admitted (PacketSourceIndex.mem_belowSide_of_mem_active hz)
      (late src.member z.re ready).2 (late src.member z.re ready).1 _ (cost z)
    have up : ε * src.term.cost z + c₀ ≤ ε * src.term.cost z + c := by linarith
    exact ⟨fun sign' α d w hw h => (h1 sign' α d w hw h).trans up, fun sign' j' α l a w hw d h => (h2 sign' j' α l a w hw d h).trans up,
      fun l w hw => (h3 l w hw).trans up, fun q hq e w hw => (h4 q hq e w hw).trans up⟩
  · exact absurd ((cutoffs src).1.symm.trans hj) (by simp)

/-- The losses of a scalar at its own sources, when these are cutoffs and the rules have bounded derivatives.
Source: `03-separation.tex:174–205`; `04-calculus.tex:46–77,407–489`. -/
theorem exists_own_losses {K : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation K (A.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U) {M : ℝ} (terminal : TerminalBounded E M) {B₀ : ℝ}
    (backs : BackgroundsBounded E U.threshold B₀) (cutoffs : CutoffOnly U) {M' : ℝ}
    (rules : ∀ i c z, z ∈ (E i).cutoffDomain c → ∀ w ∈ R.derivatives, ‖((E i).cutoff c).jet w z‖ ≤ M') {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ L, 0 ≤ c₀ ∧ ∀ c (H : RateThreshold m), c₀ ≤ c →
      (∀ i u, H.Ready (A.test i).path u → U.threshold.Ready (A.test i).path u ∧ Far (A.test i).path L u) →
      NumericalSourceLossBounds A E U D ε c H := by
  obtain ⟨c₁, L₁, c1, losses⟩ := exists_factor_losses A rooms order (S := R) U D terminal backs hε
  obtain ⟨L₂, scales⟩ := exists_scale_loss A rooms order hε
  obtain ⟨L₃, refs⟩ := exists_reference_loss A rooms order hε
  let L := max (max L₁ L₂) (max L₃ 3)
  refine ⟨max c₁ (max 1 |M'|), L, le_max_of_le_left c1, fun c H le late => ?_⟩
  have le₁ : c₁ ≤ c := (le_max_left _ _).trans le
  have le₂ : 1 ≤ c := ((le_max_left _ _).trans (le_max_right _ _)).trans le
  have le₃ : |M'| ≤ c := ((le_max_right _ _).trans (le_max_right _ _)).trans le
  have factors (src : PacketSourceIndex U) (z : ℂ) (hz : z ∈ src.active) (ready : H.Ready (A.test src.member).path z.re) :
      NumericalLossFactorsAt U D ε c src.member src.sign src.band z (src.term.cost z) := by
    obtain ⟨_, r, node, admitted, cost⟩ := cutoffs src
    obtain ⟨h1, h2, h3, h4⟩ := losses src.member src.sign src.band r node z admitted (PacketSourceIndex.mem_belowSide_of_mem_active hz)
      ((late src.member z.re ready).2.mono ((le_max_left _ _).trans (le_max_left _ _))) (late src.member z.re ready).1 _ (cost z)
    have up : ε * src.term.cost z + c₁ ≤ ε * src.term.cost z + c := by linarith
    exact ⟨fun sign' α d w hw h => (h1 sign' α d w hw h).trans up, fun sign' j' α l a w hw d h => (h2 sign' j' α l a w hw d h).trans up,
      fun l w hw => (h3 l w hw).trans up, fun q hq e w hw => (h4 q hq e w hw).trans up⟩
  have no (src : PacketSourceIndex U) {j : Fin m} (h : src.term.mechanism.joinIndex = some j) : False :=
    absurd ((cutoffs src).1.symm.trans h) (by simp)
  exact
  { cost_large := fun src z hz ready => by
      obtain ⟨_, r, node, admitted, cost⟩ := cutoffs src
      have far := (late src.member z.re ready).2
      have ref := refs src.member src.sign src.band r node z admitted (PacketSourceIndex.mem_room_of_mem_active hz)
        (far.mono ((le_max_left _ _).trans (le_max_right _ _))) src.band le_rfl
      have large := far.log src.band
      have three : (3 : ℝ) ≤ L := (le_max_right _ _).trans (le_max_right _ _)
      have := mul_le_mul_of_nonneg_left (cost z) hε.le
      linarith
    cutoff_raw_loss := fun src _ sign α w hw z hz ready demand inside => (factors src z hz ready).1 sign α demand w hw inside
    cutoff_background_raw_loss := fun src _ sign j α l asked w hw z hz ready demand inside =>
      (factors src z hz ready).2.1 sign j α l asked w hw demand inside
    cutoff_background_loss := fun src _ l w hw z hz ready => (factors src z hz ready).2.2.1 l w hw
    cutoff_rule_loss := fun src r node earlier dependent children cos later same w hw z hz ready => by
      have support := src.term.support (Function.mem_support.mpr (PacketSourceIndex.value_ne_zero_of_mem_active hz))
      rw [same] at support
      have positive := src.term.cost_positive z (PacketSourceIndex.mem_room_of_mem_active hz)
        (PacketSourceIndex.ready_of_mem_active hz) (PacketSourceIndex.value_ne_zero_of_mem_active hz)
      have := logPlusNorm_le_abs (rules src.member r z support.1 w hw)
      linarith [mul_pos hε positive]
    cutoff_normalization_loss := fun src _ r hr band w hw z hz ready => (factors src z hz ready).2.2.2 r hr band w hw
    cutoff_scale_loss := fun src _ sign j l hl z hz ready room => by
      obtain ⟨_, r, node, admitted, cost⟩ := cutoffs src
      have far := (late src.member z.re ready).2
      have := scales r admitted.dependent src.member src.sign src.band z admitted.earlier admitted.children
        (PacketSourceIndex.mem_room_of_mem_active hz) (far.mono ((le_max_right _ _).trans (le_max_left _ _))) node admitted.cosine
        sign j l hl room
      linarith [mul_le_mul_of_nonneg_left (cost z) hε.le]
    join_normalization_loss := fun src j h => (no src h).elim
    later_join_normalization_loss := fun src j h => (no src h).elim
    join_factor_loss := fun src j h => (no src h).elim }

#print axioms exists_factor_losses
#print axioms exists_cross_losses
#print axioms exists_own_losses

end Hilbert16.CleanRoom.ScaleLoss
