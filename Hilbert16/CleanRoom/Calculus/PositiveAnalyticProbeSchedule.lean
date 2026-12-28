import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticMemberInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeAdmission
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeAngleFit
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticProbeRequest
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticWindowFrameLead
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveRepliesAfter
import Hilbert16.CleanRoom.Calculus.PositiveTerminalStrips
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.Tools.JointLawGrowthReaders
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The common frame lead before the analytic probe backstep -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag} {order : ℕ} {power : ℝ}

/-- The common ordinary room of the selected frame representatives. -/
def analyticFrameRoom {Key : Type} (keys : Finset Key) (rooms : Key → Set (ComplexSpace n)) :
    Set (ComplexSpace n) :=
  ⋂ key : ↥keys, rooms key

/-- A positive common ceiling for the reserved frame representatives. -/
def analyticFrameCeiling {Key : Type} (keys : Finset Key)
    (representative : Key → PacketRequest m n k b) (j : Fin m) : ℝ :=
  1 / ((∑ key ∈ keys, 1 / (representative key).maximumJoinEpsilon j) + 1)

private theorem analyticFrameDenominator_positive {Key : Type} (keys : Finset Key)
    (representative : Key → PacketRequest m n k b) (j : Fin m) :
    0 < (∑ key ∈ keys, 1 / (representative key).maximumJoinEpsilon j) + 1 :=
  add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun key _ =>
    (one_div_pos.mpr ((representative key).maximumJoinEpsilon_positive j)).le) one_pos

theorem analyticFrameCeiling_lower {Key : Type} (keys : Finset Key)
    (representative : Key → PacketRequest m n k b) (j : Fin m) {angle : ℝ} (positive : 0 < angle)
    (covered : ∀ key ∈ keys, angle ≤ (representative key).maximumJoinEpsilon j) :
    1 / ((keys.card : ℝ) / angle + 1) ≤ analyticFrameCeiling keys representative j := by
  have total : (∑ key ∈ keys, 1 / (representative key).maximumJoinEpsilon j) ≤ (keys.card : ℝ) / angle := by
    calc
      _ ≤ ∑ _key ∈ keys, 1 / angle :=
        Finset.sum_le_sum fun key here => one_div_le_one_div_of_le positive (covered key here)
      _ = _ := by simp [div_eq_mul_inv]
  exact one_div_le_one_div_of_le (analyticFrameDenominator_positive keys representative j) (add_le_add total le_rfl)

/-- Choose the trial span, earlier step, reserve and common frame room
before the probes' working requests. The common frame lead serves each
selected request in its reserved class below the common angle ceiling.
Source: `03-separation.tex:91–112`; `04-calculus.tex:40–77,795–855`. -/
theorem exists_nativeProbeOffsets_atCommonRoom {Key : Type} {keys : Finset Key} {depth : RayDepth C}
    {representative : Key → PacketRequest m n k b} {rooms : Key → Set (ComplexSpace n)} {jets : Key → ℕ}
    (frame : AnalyticFrameStartsOnClasses C mark order power depth keys representative rooms jets)
    (opened : ∀ key ∈ keys, IsOpen (rooms key)) (contains : ∀ key ∈ keys, Blueprint.complexify b ∈ rooms key)
    (angularLead : Fin s → ℝ) :
    let ceiling := analyticFrameCeiling keys representative
    let near := analyticFrameRoom keys rooms
    ∃ frameLead span step reserve : ℝ,
      0 ≤ frameLead ∧ 0 < span ∧ 0 ≤ step ∧ 0 ≤ reserve ∧
      IsOpen near ∧ Blueprint.complexify b ∈ near ∧ (∀ j, 0 < ceiling j) ∧
      (∑ _ : Fin s, |frameLead|) ≤ step ∧ (∑ _ : Fin s, |frameLead|) < span ∧
      (∑ e : Fin s, |angularLead e|) < span ∧ span + step + 1 < reserve ∧
      ∀ (key : Fin s → Key) (working : Fin s → PacketRequest m n k b), (∀ e, key e ∈ keys) →
        (∀ e, (representative (key e)).SameBeforeCeiling (working e)) →
        (∀ e j, (working e).maximumJoinEpsilon j ≤ ceiling j) →
        ∃ side : Fin s → ℝ, ∀ e,
          WindowServesStartsAt C mark order power near (jets (key e)) (working e) (side e) frameLead := by
  classical
  intro ceiling near
  obtain ⟨frameLead, lead0, atClass⟩ := exists_reservedWindowFrameLead keys representative rooms jets frame
  have openNear : IsOpen near := isOpen_iInter_of_finite fun key : ↥keys => opened key key.2
  have inNear : Blueprint.complexify b ∈ near := mem_iInter.mpr fun key : ↥keys => contains key key.2
  have angle0 (j : Fin m) : 0 < ceiling j := one_div_pos.mpr (analyticFrameDenominator_positive keys representative j)
  have angleFits (key : Key) (here : key ∈ keys) (j : Fin m) :
      ceiling j ≤ (representative key).maximumJoinEpsilon j := by
    have nonnegative (i : Key) (_ : i ∈ keys) : 0 ≤ 1 / (representative i).maximumJoinEpsilon j :=
      (one_div_pos.mpr ((representative i).maximumJoinEpsilon_positive j)).le
    have bound := Finset.single_le_sum nonnegative here
    have large : 1 / (representative key).maximumJoinEpsilon j ≤
        (∑ i ∈ keys, 1 / (representative i).maximumJoinEpsilon j) + 1 :=
      bound.trans (le_add_of_nonneg_right zero_le_one)
    change analyticFrameCeiling keys representative j ≤ (representative key).maximumJoinEpsilon j
    simpa only [analyticFrameCeiling, one_div_one_div] using
      one_div_le_one_div_of_le (one_div_pos.mpr ((representative key).maximumJoinEpsilon_positive j)) large
  let step : ℝ := ∑ _ : Fin s, |frameLead|
  let angular : ℝ := ∑ e : Fin s, |angularLead e|
  let span := max step angular + 1
  let reserve := span + step + 2
  have step0 : 0 ≤ step := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have early : step < span := by
    change step < max step angular + 1
    linarith only [le_max_left step angular]
  have angleEarly : angular < span := by
    change angular < max step angular + 1
    linarith only [le_max_right step angular]
  have enough : span + step + 1 < reserve := by
    change span + step + 1 < span + step + 2
    linarith
  have positive := step0.trans_lt early
  have reserve0 : 0 ≤ reserve := by
    change 0 ≤ span + step + 2
    linarith only [positive, step0]
  refine ⟨frameLead, span, step, reserve, lead0, positive, step0, reserve0,
    openNear, inNear, angle0, le_rfl, early, angleEarly, enough, ?_⟩
  intro key working members classes fits
  have starts (e : Fin s) : ∃ side, WindowServesStartsAt C mark order power near (jets (key e))
      (working e) side frameLead := by
    obtain ⟨side, paid, _⟩ := atClass (key e) (members e) (working e) (classes e)
      (fun j => (fits e j).trans (angleFits (key e) (members e) j))
    have narrowed : WindowServesRoomsAt C mark order power near depth (jets (key e)) (working e) side frameLead :=
      paid.raiseLead le_rfl (iInter_subset (fun i : ↥keys => rooms i) ⟨key e, members e⟩)
    exact ⟨side, narrowed.startsAt⟩
  exact ⟨fun e => Classical.choose (starts e), fun e => Classical.choose_spec (starts e)⟩

#print axioms analyticFrameCeiling_lower
#print axioms exists_nativeProbeOffsets_atCommonRoom

end Hilbert16.CleanRoom.PositiveAnalytic

/-! # The finite schedule of framed analytic probes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {K : Fin s → PacketCore Tag F n b}
  {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}

/-- The native probe ceiling leaves fourfold clearance under both the
cleanup ceiling of each key and the common geometric frame ceiling. -/
def analyticProbeCeiling {Key : Type} (keys : Finset Key) (representative : Key → PacketRequest m n k b)
    (ceiling : Key → Fin m → ℝ) (j : Fin m) : ℝ :=
  (keys.toList.map (fun i => min (ceiling i j) (analyticFrameCeiling keys representative j) / 4)).foldr min 1

theorem analyticProbeCeiling_lower {Key : Type} (keys : Finset Key) (representative : Key → PacketRequest m n k b)
    (ceiling : Key → Fin m → ℝ) (j : Fin m) {lower angle : ℝ}
    (unit : lower ≤ 1) (positive : 0 < angle)
    (geometry : ∀ i ∈ keys, angle ≤ (representative i).maximumJoinEpsilon j)
    (frame : 4 * lower ≤ 1 / ((keys.card : ℝ) / angle + 1))
    (cleanup : ∀ i ∈ keys, 4 * lower ≤ ceiling i j) :
    lower ≤ analyticProbeCeiling keys representative ceiling j := by
  have each (x : ℝ) (present : x ∈ keys.toList.map
      (fun i => min (ceiling i j) (analyticFrameCeiling keys representative j) / 4)) : lower ≤ x := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp present
    apply (le_div_iff₀ (show (0 : ℝ) < 4 by norm_num)).mpr
    rw [mul_comm lower]
    exact le_min (cleanup i (Finset.mem_toList.mp hi))
      (frame.trans (analyticFrameCeiling_lower keys representative j positive geometry))
  unfold analyticProbeCeiling
  generalize keys.toList.map (fun i => min (ceiling i j) (analyticFrameCeiling keys representative j) / 4) = values at each ⊢
  induction values with
  | nil => exact unit
  | cons x xs ih =>
    exact le_min (each x (List.mem_cons_self ..)) (ih fun y hy => each y (List.mem_cons_of_mem _ hy))

/-- With one probe class per operand, a lower ceiling is fixed by the
operand count and lower bounds on the geometric and cleanup angles.
Source: `03-separation.tex:91–147` and `04-calculus.tex:504–534`. -/
def initialAnalyticProbeCap (s : ℕ) (geometryFloor cleanupFloor : Fin m → ℝ) (j : Fin m) : ℝ :=
  min 1 (min (cleanupFloor j / 4) ((1 / ((s : ℝ) / geometryFloor j + 1)) / 4))

theorem initialAnalyticProbeCap_positive (s : ℕ) {geometryFloor cleanupFloor : Fin m → ℝ} (j : Fin m)
    (geometry0 : 0 < geometryFloor j) (cleanup0 : 0 < cleanupFloor j) :
    0 < initialAnalyticProbeCap s geometryFloor cleanupFloor j := by
  have four : (0 : ℝ) < 4 := by norm_num
  have denominator : 0 < (s : ℝ) / geometryFloor j + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg s) geometry0.le) one_pos
  exact lt_min one_pos (lt_min (div_pos cleanup0 four) (div_pos (one_div_pos.mpr denominator) four))

/-- The cap chosen with the operand count supplies the geometric and
cleanup comparisons for any collection with at most that many probes. -/
theorem initialAnalyticProbeCap_bounds {count s : ℕ} (size : count ≤ s)
    {geometryFloor cleanupFloor : Fin m → ℝ} (j : Fin m) (geometry0 : 0 < geometryFloor j)
    {angle : ℝ} (held : angle ≤ initialAnalyticProbeCap s geometryFloor cleanupFloor j) :
    angle ≤ 1 ∧ 4 * angle ≤ 1 / ((count : ℝ) / geometryFloor j + 1) ∧ 4 * angle ≤ cleanupFloor j := by
  have four : (0 : ℝ) < 4 := by norm_num
  have unit : angle ≤ 1 := held.trans (min_le_left _ _)
  have geometry : angle ≤ (1 / ((s : ℝ) / geometryFloor j + 1)) / 4 :=
    held.trans ((min_le_right _ _).trans (min_le_right _ _))
  have cleanup : angle ≤ cleanupFloor j / 4 :=
    held.trans ((min_le_right _ _).trans (min_le_left _ _))
  have countLe : (count : ℝ) ≤ s := Nat.cast_le.mpr size
  have denLe : (count : ℝ) / geometryFloor j + 1 ≤ (s : ℝ) / geometryFloor j + 1 :=
    add_le_add (div_le_div_of_nonneg_right countLe geometry0.le) le_rfl
  have den0 : 0 < (count : ℝ) / geometryFloor j + 1 :=
    add_pos_of_nonneg_of_pos (div_nonneg (Nat.cast_nonneg count) geometry0.le) one_pos
  rw [mul_comm 4 angle]
  exact ⟨unit, ((le_div_iff₀ four).mp geometry).trans (one_div_le_one_div_of_le den0 denLe),
    (le_div_iff₀ four).mp cleanup⟩

theorem initialAnalyticProbeCap_le {geometryFloor cleanupFloor : Fin m → ℝ}
    (representative : Fin s × Unit → PacketRequest m n k b) (ceiling : Fin s × Unit → Fin m → ℝ) (j : Fin m)
    (geometry0 : 0 < geometryFloor j)
    (geometry : ∀ i, geometryFloor j ≤ (representative i).maximumJoinEpsilon j)
    (cleanup : ∀ i, cleanupFloor j ≤ ceiling i j) :
    initialAnalyticProbeCap s geometryFloor cleanupFloor j ≤ analyticProbeCeiling Finset.univ representative ceiling j := by
  have size : (Finset.univ : Finset (Fin s × Unit)).card ≤ s := by
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, Nat.mul_one, le_rfl]
  obtain ⟨unit, frame, cleanupFloorPaid⟩ := initialAnalyticProbeCap_bounds size j geometry0
    (le_rfl : initialAnalyticProbeCap s geometryFloor cleanupFloor j ≤ _)
  exact analyticProbeCeiling_lower _ _ _ j unit geometry0 (fun i _ => geometry i) frame
    (fun i _ => cleanupFloorPaid.trans (cleanup i))

#print axioms initialAnalyticProbeCap_bounds

/-- The finite admission bounds reserve the trial span before the
actual cleanup replies are selected. Each frame then serves the
admission of the selected working request, at the same fixed lead.
The extra backstep slack can be supplied after the trial span.
Source: `03-separation.tex:91–147`; `04-calculus.tex:34–77,494–537,795–855`. -/
theorem exists_reservedFramedNativeProbes_withAdmission
    {order : ℕ} {power : ℝ} {depth : RayDepth C} {Key : Type} {keys : Finset (Fin s × Key)}
    (representative : Fin s × Key → PacketRequest m n k b) (rooms : Fin s × Key → Set (ComplexSpace n))
    (jets : Fin s × Key → ℕ)
    (frame : AnalyticFrameStartsOnClasses C mark order power depth keys representative rooms jets)
    (opened : ∀ i ∈ keys, IsOpen (rooms i)) (contains : ∀ i ∈ keys, Blueprint.complexify b ∈ rooms i)
    (datum : ∀ e, PacketData (K e)) (continuation : ∀ e, RoomComplexPathSupply (K e) (datum e))
    (nominal selected : Fin s × Key → PacketRequest m n k b)
    (ceiling : Fin s × Key → Fin m → ℝ) (positive : ∀ i ∈ keys, ∀ j, 0 < ceiling i j)
    (lead bound : Fin s × Key → ℝ)
    (admission : Fin s → PacketRequest m n k b → ℝ) (admission0 : ∀ e Q, 0 ≤ admission e Q)
    (classes : ∀ i ∈ keys, (selected i).SameBeforeCeiling (representative i))
    (reply : ∀ i ∈ keys, CleanupProbeReplyWithReserve (datum i.1) (continuation i.1) mark (nominal i)
      (selected i) (ceiling i) (lead i) (admission i.1) (bound i)) :
    let cap := analyticProbeCeiling keys representative ceiling
    let near := analyticFrameRoom keys rooms
    ∃ frameLead span step reserve : ℝ,
      0 ≤ frameLead ∧ 0 < span ∧ 0 ≤ step ∧ 0 ≤ reserve ∧ IsOpen near ∧ Blueprint.complexify b ∈ near ∧
      (∀ j, 0 < cap j) ∧
      (∑ _ : Fin s, |frameLead|) ≤ step ∧ (∑ _ : Fin s, |frameLead|) < span ∧
      span + step + 1 < reserve ∧
      ∀ key : Fin s → Key, (∀ e, (e, key e) ∈ keys) →
        (∑ e : Fin s, (|lead (e, key e)| + max (bound (e, key e)) 0)) < span ∧
      ∀ O : PacketRequest m n k b, (∀ e, (nominal (e, key e)).retainedJoins = O.retainedJoins) →
        (∀ j ∈ O.retainedJoins, O.maximumJoinEpsilon j ≤ cap j) →
        ∀ (backstepSlack : ℝ), 0 ≤ backstepSlack →
        ∃ (settled : PacketRequest m n k b) (probe prepared : Fin s → PacketRequest m n k b) (side : Fin s → ℝ),
          O.SameBeforeCeiling settled ∧ LaterRequestExtension O settled ∧ settled.backstep = O.backstep ∧
          (∑ e, |side e|) ≤ settled.minimumSideWeight ∧
          (∑ e, (|lead (e, key e)| + admission e (prepared e))) < span ∧
          ∀ e,
            let W := ((datum e).plan (prepared e)).working
            (representative (e, key e)).SameBeforeCeiling W ∧ (probe e).Refines W ∧
            (∀ j, 4 * settled.maximumJoinEpsilon j ≤ W.maximumJoinEpsilon j) ∧
            settled.backstep + reserve + backstepSlack + 1 ≤ (probe e).backstep ∧
            (nominal (e, key e)).derivatives ⊆ (probe e).derivatives ∧
            (∀ t ∈ (nominal (e, key e)).transitions, t ∈ (probe e).transitions) ∧
            WindowServesStartsAt C mark order power near (jets (e, key e))
              (W.withBackstep (W.backstep + admission e (prepared e))
                (le_add_of_nonneg_right (admission0 e (prepared e)))) (side e) frameLead ∧
            RepliesAfterUsing .bounded (datum e) (continuation e) mark (prepared e) (probe e)
              (sourceCleanupCut (K e) (probe e)) (lead (e, key e)) := by
  intro cap near
  let cost (i : Fin s × Key) := |lead i| + max (bound i) 0
  have cost0 (i : Fin s × Key) : 0 ≤ cost i := add_nonneg (abs_nonneg _) (le_max_right _ _)
  let leadBound : ℝ := ∑ i ∈ keys, cost i
  have bound0 : 0 ≤ leadBound := Finset.sum_nonneg fun i _ => cost0 i
  obtain ⟨frameLead, span, step, reserve, early, span0, step0, reserve0,
    openNear, inNear, framePositive, backStep, backEarly, leadEarly, enough, starts⟩ :=
    exists_nativeProbeOffsets_atCommonRoom (s := s) frame opened contains (fun _ => leadBound)
  let frameCap := analyticFrameCeiling keys representative
  have cap0 (j : Fin m) : 0 < cap j := by
    apply foldr_min_one_pos
    intro x hx
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp hx
    exact div_pos (lt_min (positive i (Finset.mem_toList.mp member) j) (framePositive j)) (by norm_num)
  have capLe (i : Fin s × Key) (member : i ∈ keys) (j : Fin m) : cap j ≤ min (ceiling i j) (frameCap j) / 4 :=
    foldr_min_one_le (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr member, rfl⟩)
  refine ⟨frameLead, span, step, reserve, early, span0, step0, reserve0, openNear, inNear, cap0,
    backStep, backEarly, enough, ?_⟩
  intro key reserved
  have cappedLeads : (∑ e : Fin s, cost (e, key e)) ≤ (∑ _ : Fin s, |leadBound|) := by
    apply Finset.sum_le_sum
    intro e _
    rw [abs_of_nonneg bound0]
    exact Finset.single_le_sum (fun i _ => cost0 i) (reserved e)
  refine ⟨cappedLeads.trans_lt leadEarly, ?_⟩
  intro O joins fits backstepSlack slack0
  let caseKey (e : Fin s) := (e, key e)
  let boundedFrame (e : Fin s) : PacketRequest m n k b :=
    { representative (caseKey e) with
      maximumJoinEpsilon := frameCap
      maximumJoinEpsilon_positive := framePositive }
  have frameClass (e : Fin s) : (representative (caseKey e)).SameBeforeCeiling (boundedFrame e) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let reserve1 : 0 ≤ reserve + backstepSlack + 1 := add_nonneg (add_nonneg reserve0 slack0) zero_le_one
  let input (e : Fin s) := cleanupProbeInput (nominal (caseKey e)) O
  let probe (e : Fin s) := cleanupProbeAtFrameCeiling (input e) reserve1 frameCap framePositive
  have admitted (e : Fin s) (j : Fin m) (hj : j ∈ (input e).retainedJoins) :
      (input e).maximumJoinEpsilon j ≤ min (ceiling (caseKey e) j) ((boundedFrame e).maximumJoinEpsilon j) / 4 :=
    (fits j (joins e ▸ hj)).trans (capLe (caseKey e) (reserved e) j)
  choose prepared into inClass below held paid answer using
    fun e => reply (caseKey e) (reserved e) (boundedFrame e)
      ((classes (caseKey e) (reserved e)).trans (frameClass e)) (input e)
      (cleanupProbeInput_sameBeforeCeiling (nominal (caseKey e)) O) (admitted e) (reserve + backstepSlack + 1) reserve1
  let W (e : Fin s) := ((datum e).plan (prepared e)).working
  have same (e : Fin s) : (representative (caseKey e)).SameBeforeCeiling (W e) := (frameClass e).trans (inClass e)
  let reference (e : Fin s) := (W e).withBackstep ((W e).backstep + admission e (prepared e))
    (le_add_of_nonneg_right (admission0 e (prepared e)))
  have referenceClass (e : Fin s) : (representative (caseKey e)).SameBeforeCeiling (reference e) :=
    (same e).trans (sameBeforeCeiling_withBackstep _ _ _)
  obtain ⟨side, serves⟩ := starts caseKey reference reserved referenceClass below
  have leads : (∑ e : Fin s, (|lead (e, key e)| + admission e (prepared e))) ≤
      (∑ e : Fin s, cost (e, key e)) :=
    Finset.sum_le_sum fun e _ => add_le_add le_rfl ((paid e).trans (le_max_left _ _))
  have retains (e : Fin s) (j : Fin m) (hj : j ∈ O.retainedJoins) :
      4 * O.maximumJoinEpsilon j ≤ (W e).maximumJoinEpsilon j :=
    (held e j ((joins e).symm ▸ hj)).ge
  obtain ⟨settled, settledClass, later, back, sideFit, angles, _⟩ :=
    exists_controls_of_cleanupProbes O (fun e => nominal (caseKey e)) W side joins retains
  have time (e : Fin s) : settled.backstep + reserve + backstepSlack + 1 ≤ (probe e).backstep := by
    rw [back]
    change O.backstep + reserve + backstepSlack + 1 ≤ O.backstep + (reserve + backstepSlack + 1)
    linarith
  refine ⟨settled, probe, prepared, side, settledClass, later, back, sideFit, (leads.trans cappedLeads).trans_lt leadEarly, fun e => ?_⟩
  have demands := cleanupProbe_demands (input e) reserve1
  exact ⟨same e, into e, angles e, time e, demands.2.1, demands.2.2, serves e, answer e⟩

#print axioms exists_reservedFramedNativeProbes_withAdmission

end Hilbert16.CleanRoom.PositiveAnalytic

/-! # The prepared operand reads from a finite probe schedule -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ e, ZeroCoefficientData (A.core e)}

/-- The common frame room restricted to the boxes of the actual
working representatives of all reserved probes. -/
def analyticProbeRoom {Key : Type} (keys : Finset Key) (representative : Key → PacketRequest m n k b)
    (rooms : Key → Set (ComplexSpace n)) : Set (ComplexSpace n) :=
  (⋂ key : ↥keys, (representative key).ordinary.larger) ∩ analyticFrameRoom keys rooms

theorem analyticProbeRoom_open {Key : Type} (keys : Finset Key)
    (representative : Key → PacketRequest m n k b) (rooms : Key → Set (ComplexSpace n))
    (opened : ∀ i ∈ keys, IsOpen (rooms i)) : IsOpen (analyticProbeRoom keys representative rooms) :=
  (isOpen_iInter_of_finite fun i : ↥keys => (representative i.val).ordinary.larger_open).inter
    (isOpen_iInter_of_finite fun i : ↥keys => opened i i.2)

theorem analyticProbeRoom_contains {Key : Type} (keys : Finset Key)
    (representative : Key → PacketRequest m n k b) (rooms : Key → Set (ComplexSpace n))
    (contains : ∀ i ∈ keys, Blueprint.complexify b ∈ rooms i) :
    Blueprint.complexify b ∈ analyticProbeRoom keys representative rooms :=
  ⟨mem_iInter.mpr fun i => (representative i.val).ordinary.closure_inside
    (subset_closure (representative i.val).ordinary.contains_germ),
    mem_iInter.mpr fun i : ↥keys => contains i i.2⟩

/-- The retained compact set fits the probe room when each selected box
contains it and the frame services cover its common neighbourhood.
Source: `03-separation.tex:91–112,142–147`; `04-calculus.tex:34–77`. -/
theorem analyticProbeRoom_fit_of_selected {Key : Type} (keys : Finset Key)
    {selected representative : Key → PacketRequest m n k b}
    {rooms : Key → Set (ComplexSpace n)} {K near : Set (ComplexSpace n)}
    (classes : ∀ i ∈ keys, (selected i).SameBeforeCeiling (representative i))
    (probeFit : ∀ i ∈ keys, K ⊆ (selected i).ordinary.larger)
    (frameFit : ∀ i ∈ keys, near ⊆ rooms i) (within : K ⊆ near) :
    K ⊆ analyticProbeRoom keys representative rooms := by
  intro z hz
  refine ⟨mem_iInter.mpr fun i => ?_, mem_iInter.mpr fun i : ↥keys => frameFit i i.2 (within hz)⟩
  exact (classes i i.2).ordinary ▸ probeFit i i.2 hz

#print axioms analyticProbeRoom_open
#print axioms analyticProbeRoom_contains
#print axioms analyticProbeRoom_fit_of_selected

end Hilbert16.CleanRoom.PositiveAnalytic
