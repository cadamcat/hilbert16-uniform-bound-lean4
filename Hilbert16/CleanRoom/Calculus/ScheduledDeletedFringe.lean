import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularNegativeLabelThroughMarks
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.InnerPowerPlacement
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveAngularPresence
import Hilbert16.CleanRoom.Calculus.PositiveSequential
import Hilbert16.CleanRoom.Calculus.ReservedLabelEstimate
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledGapService
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrialLogPerturbation
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowWorkingLabelValue
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # The value of a deleted child on the actual gap fringe

The original request pays the domain of the child. After fixing
the marked reading, reduce the angle and raise the minimum side
weight so that the whole owning fringe is in the inner region
of this reading.
Source: `03-separation.tex:91–147,1053–1115,1335–1354`,
`04-calculus.tex:34–77,494–537`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {R W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι}
  {seed : ∀ i, PacketFlagEvaluation C (A.test i)} {O : FlagPacketResponse A seed}
  {d : DeletedChild C}

theorem DeletedChild.used (d : DeletedChild C) (gaps : GapTransitionsAtBands R)
    (pay : (gapInventory C R).Refines W) :
    (⟨d.sign, PacketLabel.child d.band 0 d.exponent, none, d.band, .fringe⟩ : PacketDomainUse m) ∈ W.domainUses := by
  obtain ⟨⟨s, j, π, budget⟩, ht, hs, hj, zero, pos⟩ := gaps d.sign d.band
  dsimp only at hs hj zero pos
  subst s j
  rw [zero] at ht
  let t : TransitionRequest m := ⟨d.sign, d.band, 0, budget⟩
  apply pay.2.2.2.1
  apply gapInventory_child (K := C) t ht rfl
  exact ((sourcePrefixTruncation C.tree d.sign d.band 0 budget).exact_terms d.exponent).mpr
    ⟨d.member, d.negative.trans (sourcePrefixTruncation_positive _ _ _ _ _)⟩

theorem DeletedChild.domain (d : DeletedChild C) (O : FlagPacketResponse A seed)
    (gaps : GapTransitionsAtBands R) (pay : (gapInventory C R).Refines W) (i : ι) :
    (O.family.test i).admittedRegion O.bounds.threshold d.sign d.band .fringe ⊆
      (O.evaluation i).domain d.sign (PacketLabel.child d.band 0 d.exponent) := by
  intro z hz
  exact (O.bounds.coverage i z hz.2).1 _ _
    (Or.inr ⟨_, d.used gaps pay, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz.1⟩)

def DeletedChild.JetAt (d : DeletedChild C) (O : FlagPacketResponse A seed)
    (w : List (ComplexDerivativeSlot (n + k))) (rate lead : ℝ) : Prop :=
  ∃ (M : ℝ) (H : RateThreshold m), 0 ≤ M ∧ CommonFar A H ∧
    ∀ i z, z ∈ ((O.family.test i).geometry.room d.sign d.band).fringe →
      ForwardTarget A H i z → lead ≤ familyLead A i z →
        ‖((O.evaluation i).raw d.sign (PacketLabel.child d.band 0 d.exponent)).jet w z‖ ≤
          M * Real.exp (-rate * (A.test i).path.joinCost d.band z.re)

/-- A longer, carried reference on exactly the working paths. The
reserve is chosen before the backstep used by the covering trials.
Source: `04-calculus.tex:46–77,795–869`. -/
def ChildReference (V : ServedChart K) (A : ControlledPacketTests F b W ι) (lead : ℝ) : Prop :=
  ∃ (reserve : ℝ) (pos : 0 ≤ reserve), lead ≤ reserve ∧
    ∃ B : ControlledPacketTests F b (W.familyAdmission reserve pos) ι,
      (∀ i, A.test i = (B.test i).weaken (W.refines_familyAdmission pos)) ∧
        B.InAngularRooms ∧ ChartCarries V.chart V.power B

theorem ChildReference.mono {lead time : ℝ} (h : ChildReference V A lead)
    (le : time ≤ lead) : ChildReference V A time := by
  obtain ⟨r, p, enough, rest⟩ := h
  exact ⟨r, p, le.trans enough, rest⟩

def DeletedChild.UniformJet (d : DeletedChild C) (V : ServedChart K)
    (U : Set (ComplexSpace n)) (cap : Fin m → ℝ) (rate : ℝ)
    (w : List (ComplexDerivativeSlot (n + k))) (J : ℕ) (side : ℝ → ℝ) (lead : ℝ) : Prop :=
  ∀ {R W : PacketRequest m n k b}, GapTransitionsAtBands R → (gapInventory C R).Refines W →
    closure W.ordinary.larger ⊆ U → (∀ j, W.maximumJoinEpsilon j ≤ cap j) →
    J ≤ W.jetOrder → J ≤ W.taylorOrder → side W.backstep ≤ W.minimumSideWeight → w ∈ R.derivatives →
    ∀ {ι : Type} {A : ControlledPacketTests F b W ι} {seed : ∀ i, PacketFlagEvaluation C (A.test i)}
      (O : FlagPacketResponse A seed) {hard : FamilyControls m},
      A.WithinWindowControls hard → (∀ i, (A.test i).geometry.sidePower ≤ V.power) →
      (∀ i, (seed i).lift = V.mark (A.test i).path.freeLog) → CommonFar A A.threshold →
      O.family.test = A.test → ChildReference V A lead → d.JetAt O w rate lead

set_option maxHeartbeats 1800000 in
theorem DeletedChild.MarkedValue.fringe (read : d.MarkedValue V) :
    ∃ (U : Set (ComplexSpace n)) (cap : Fin m → ℝ) (rate : ℝ) (J : ℕ) (side lead : ℝ),
      IsOpen U ∧ Blueprint.complexify b ∈ U ∧ (∀ j, 0 < cap j) ∧ 0 < rate ∧ 0 ≤ lead ∧
        d.UniformJet V U cap rate [] J (fun _ => side) lead := by
  obtain ⟨U, J, floor, cap, lead, angle, weight, rate, op, mem, cap0, lead0, angle0, rate0, value⟩ := read
  refine ⟨U, fun j => min (cap j) (angle / 2), rate, J, max floor weight, lead, op, mem,
    fun j => lt_min (cap0 j) (half_pos angle0), rate0, lead0, ?_⟩
  intro R W gaps pay inside small jet taylor side _ ι A seed O hard within powers marks rates tests _
  have admission : NegativeLabelMarkedAdmission (C := C) V.power A (fun i => (seed i).lift) :=
    ⟨powers, seed, fun _ => rfl⟩
  obtain ⟨q, bound⟩ := value W jet taylor (le_of_max_le_left side)
    (fun j => (small j).trans (min_le_left _ _)) (subset_closure.trans inside) ι A _ hard within admission marks
    O.family O.evaluation O.same_inputs (fun i => funext fun s => funext fun j => (O.lifts i s j).symm)
    (fun i => O.domain_subset i d.sign d.band) (fun i u _ _ => by rw [tests])
    O.bounds.threshold (d.domain O gaps pay)
  obtain ⟨H, common, late⟩ := controlledFamily_lateFloors O.family 11 (by norm_num : (0 : ℝ) < 1 / 10)
  have names : CommonFar A O.bounds.threshold := by
    intro e he
    obtain ⟨t, ht, eq⟩ := O.bounds.threshold_expressions e he
    obtain ⟨s, hs, same⟩ := O.family_threshold_expressions t ht
    rw [eq, same]
    exact rates s hs
  let L := leafThreshold O.bounds.threshold q
  refine ⟨(q : ℝ) + 1, ⟨L.comparisons ++ H.comparisons⟩, by positivity,
    (names.append (rateGapLevelThreshold_commonFar A q)).append common, ?_⟩
  intro i z fringe ready after
  let T := O.family.test i
  have cut := T.cut_le_re_of_mem_room fringe.1
  have started := T.geometry.commonStart_lt_of_mem_room fringe.1
  obtain ⟨error, high, _⟩ := late i z.re (T.geometry.path_start.trans_lt started)
    ((O.ready_iff i H z.re).mpr ready.right.2.2)
  have eps := (T.join_epsilon_guard d.band).trans ((small d.band).trans (min_le_right _ _))
  have sideHigh := (le_of_max_le_right side).trans T.side_weight_guard
  have level : T.geometry.sidePower ≤ min V.power 4 :=
    le_min (by unfold T; rw [tests]; exact powers i) T.geometry.sidePower_upper
  have inner := innerVerticalAt_of_mem_fringe T fringe
    ((O.family.geometry_error_bound i _ cut).trans error) (high d.band).1
    (by linarith : 2 * T.geometry.epsilon d.band ≤ angle) sideHigh level (min_le_right _ _)
  have price := bound i z ⟨fringe, cut, (O.ready_iff i L _).mpr ready.left.2.2⟩
    (by unfold familyLead at after; linarith) inner
  rw [show (A.test i).path = T.path from congrArg PacketTest.path (congrFun tests i).symm]
  exact price

#print axioms DeletedChild.domain
#print axioms DeletedChild.MarkedValue.fringe

end Hilbert16.CleanRoom.Route
