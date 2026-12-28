import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.CutoffControlGrowth
import Hilbert16.CleanRoom.Calculus.CutoffFactorControl
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.DefectSources
import Hilbert16.CleanRoom.Calculus.ListReplyWithin
import Hilbert16.CleanRoom.Calculus.PointBounds
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.ListedLawDefs.ColumnLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.RequestRooms.AngularRooms
/-! # The reply of a list from estimates at points

When every member of a list has estimates at points on one controlled family, with common safe columns, the list has its joint
reply: the bounds of every member with the given truncations, one threshold, and the losses of every member at the cutoff
sources of every other one.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,407–489,1068–1087`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.Series
open scoped Topology

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b} {ι : Type}

/-- Finitely many thresholds in the rates and gaps have a common one. -/
theorem exists_common_threshold {R : PacketRequest m n k b} (A : ControlledPacketTests F b R ι) (H : Fin v → RateThreshold m)
    (common : ∀ e, CommonFar A (H e)) : ∃ G : RateThreshold m, CommonFar A G ∧
      ∀ {P : FreePath F} {u : ℝ}, G.Ready P u → ∀ e, (H e).Ready P u := by
  refine ⟨⟨(List.finRange v).flatMap fun e => (H e).comparisons⟩, fun d hd => ?_, fun ready e d hd => ?_⟩
  · obtain ⟨e, _, h⟩ := List.mem_flatMap.mp hd
    exact common e d h
  · exact ready d (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hd⟩)

/-- The joint reply from point estimates keeps the cutoff, collar, and
fringe precisions on the same estimates as its short windows.
Source: `03-separation.tex:78–205`; `04-calculus.tex:46–158,407–489,1068–1087`. -/
theorem listReplyWithin_of_points_withPrecisions {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι} {L : Fin v → FrameAtom C}
    {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    {width : ℝ} (rooms : A.InAngularRooms) (order : m + 3 ≤ W.controls.taylorOrder)
    (E : ∀ e i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (lifts : ∀ e i, (E e i).lift = (seed e i).lift)
    (agree : ∀ e i c word z, z ∈ (E e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((E e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z)
    {H : RateThreshold m} {c p : ℝ} (commonH : CommonFar A H) {joinPrecision : Fin v → ℝ}
    (points : ∀ e, PointEstimates (A.withItems (W.items e)) (E e) H c p (joinPrecision e))
    (joinPositive : ∀ e, 0 < joinPrecision e)
    (transitions : ∀ e, PointTransitions (A.withItems (W.items e)) (E e) H c (cuts e))
    (rule : ∀ e, (L e).core.Cutoff) (live : ∀ e i, Live (E e i) (rule e)) {M : ℝ}
    (rules : ∀ e i c z, z ∈ (E e i).cutoffDomain c → ∀ w ∈ (W.items e).derivatives, ‖((E e i).cutoff c).jet w z‖ ≤ M)
    (columns : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), H.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), ∀ e, SafeColumn (E e i) H c u)
    (growth : ∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (E e) Q (G e Q))
    {far : RateThreshold m} (common : CommonFar A far)
    (good : ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
      GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - width) (u + width))
        (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u → SafeColumn (E e i) H c u) :
    ∃ J : OwnEstimates W A L,
      (∀ e, (J.bounds e).sourcePrecision = min (p / 2) 1 ∧
        (J.bounds e).joinPrecision = joinPrecision e ∧ (J.bounds e).fringePrecision = p) ∧
      ListReplyWithinAt W A L cuts seed G Good width J := by
  classical
  have each (e : Fin v) :=
    (points e).exists_boundsWithPrecisions (joinPositive e) (transitions e) rooms order (live e) (rules e)
  choose B sourcePrec joinPrec fringePrec common' weaker constant cutoffs own cut back using each
  obtain ⟨T, commonT, readyT⟩ := exists_common_threshold A (fun e => (B e).threshold) common'
  refine ⟨{
    evaluation := E
    bounds := B
    threshold := ⟨H.comparisons ++ T.comparisons⟩
    threshold_expressions := ?_
    bounds_ready := fun e i u ready => readyT ((RateThreshold.ready_append H T).mp ready).2 e
    bounds_rates := common'
    joinWeight := 0
    joinWeight_nonnegative := le_rfl
    join_room := fun e src j join => absurd ((cutoffs e src).1.symm.trans join) (by simp)
    own_losses := own
    cross_losses := fun ε hε => ?_
    cutoff_sources := fun e src => (cutoffs e src).1
    cutoff_control := fun e => (cutoffFactorControl_of_growth (A.withItems (W.items e)) (B e) (points e).terminal (B₀ := c)
      (fun i sign j l z hz ready w hw => (points e).backgrounds i sign j l z hz (weaker e i _ ready) w hw)).mono
      fun i u ready => readyT ((RateThreshold.ready_append H T).mp ready).2 e
    safe_columns := fun i a after ready => ?_ }, fun e => ⟨sourcePrec e, joinPrec e, fringePrec e⟩, lifts, agree, cut, back, growth,
      ⟨far.comparisons ++ (H.comparisons ++ T.comparisons)⟩, ?_, fun i z target => ?_, fun e i u after target inside =>
        SafeColumn.mono (good e i u after ⟨target.1, target.2.1, fun d hd => target.2.2 d (List.mem_append_left _ hd)⟩ inside)
          (weaker e i) (constant e)⟩
  · exact (commonH.append commonT).expressions
  · choose c₀ L₀ c0 loss using fun x : Fin v × Fin v => exists_cross_losses A rooms order (B x.1) (B x.2) (points x.1).terminal
      (B₀ := c) (fun i sign j l z hz ready w hw => (points x.1).backgrounds i sign j l z hz (weaker x.1 i _ ready) w hw)
      (cutoffs x.2) hε
    obtain ⟨L', hL⟩ := (Set.finite_range L₀).bddAbove
    refine ⟨∑ x, c₀ x, farThreshold m L', Finset.sum_nonneg fun x _ => c0 x, farThreshold_common A L', fun e e' src => ?_⟩
    refine loss (e, e') _ 0 _ (Finset.single_le_sum (f := c₀) (fun x _ => c0 x) (Finset.mem_univ (e, e'))) (fun i u ready => ?_) src
    have one := (RateThreshold.ready_append ⟨(B e).threshold.comparisons ++ (B e').threshold.comparisons⟩ (farThreshold m L')).mp ready
    exact ⟨((RateThreshold.ready_append (B e).threshold (B e').threshold).mp one.1).1,
      (farThreshold_ready one.2).mono (hL (mem_range_self _))⟩
  · obtain ⟨u, hu, column⟩ := columns i a after fun u hu => ((RateThreshold.ready_append H T).mp (ready u hu)).1
    exact ⟨u, hu, fun e => SafeColumn.mono (column e) (weaker e i) (constant e)⟩
  · exact common.append (commonH.append commonT)
  · exact ((RateThreshold.ready_append far _).mp target.2.2).2

/-- The joint reply of a list from estimates at one common precision. -/
theorem listReplyWithin_of_points {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι} {L : Fin v → FrameAtom C}
    {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    {width : ℝ} (rooms : A.InAngularRooms) (order : m + 3 ≤ W.controls.taylorOrder)
    (E : ∀ e i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (lifts : ∀ e i, (E e i).lift = (seed e i).lift)
    (agree : ∀ e i c word z, z ∈ (E e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((E e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z)
    {H : RateThreshold m} {c p : ℝ} (commonH : CommonFar A H) (points : ∀ e, PointEstimates (A.withItems (W.items e)) (E e) H c p)
    (transitions : ∀ e, PointTransitions (A.withItems (W.items e)) (E e) H c (cuts e))
    (rule : ∀ e, (L e).core.Cutoff) (live : ∀ e i, Live (E e i) (rule e)) {M : ℝ}
    (rules : ∀ e i c z, z ∈ (E e i).cutoffDomain c → ∀ w ∈ (W.items e).derivatives, ‖((E e i).cutoff c).jet w z‖ ≤ M)
    (columns : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), H.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), ∀ e, SafeColumn (E e i) H c u)
    (growth : ∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (E e) Q (G e Q))
    {far : RateThreshold m} (common : CommonFar A far)
    (good : ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
      GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - width) (u + width))
        (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u → SafeColumn (E e i) H c u) :
    ListReplyWithin W A L cuts seed G Good width := by
  obtain ⟨J, _, reply⟩ := listReplyWithin_of_points_withPrecisions rooms order E lifts agree commonH points
    (fun e => (points e).precision) transitions rule live rules columns growth common good
  exact ⟨J, reply⟩

/-- The point estimates give a list reply on the working request’s safe window. -/
theorem listReply_of_points {W : ListRequest m n k v b} {A : ControlledPacketTests F b W.controls ι} {L : Fin v → FrameAtom C}
    {cuts : ∀ e, WorkingCuts (L e).core (W.member e)}
    {seed : ∀ e i, PacketFlagEvaluation (L e).core ((A.withItems (W.items e)).test i)}
    {G : Fin v → PacketRequest m n k b → ℝ} {Good : (Bool → Fin m → Tag) → Option (Fin m) → Set (Space (n + k))}
    (rooms : A.InAngularRooms) (order : m + 3 ≤ W.controls.taylorOrder)
    (E : ∀ e i, PacketEvaluation (L e).core ((A.withItems (W.items e)).test i))
    (lifts : ∀ e i, (E e i).lift = (seed e i).lift)
    (agree : ∀ e i c word z, z ∈ (E e i).cutoffDomain c → z ∈ (seed e i).cutoffDomain c →
      ((E e i).cutoff c).jet word z = ((seed e i).cutoff c).jet word z)
    {H : RateThreshold m} {c p : ℝ} (commonH : CommonFar A H) (points : ∀ e, PointEstimates (A.withItems (W.items e)) (E e) H c p)
    (transitions : ∀ e, PointTransitions (A.withItems (W.items e)) (E e) H c (cuts e))
    (rule : ∀ e, (L e).core.Cutoff) (live : ∀ e i, Live (E e i) (rule e)) {M : ℝ}
    (rules : ∀ e i c z, z ∈ (E e i).cutoffDomain c → ∀ w ∈ (W.items e).derivatives, ‖((E e i).cutoff c).jet w z‖ ≤ M)
    (columns : ∀ i a, (A.test i).geometry.commonStart < a →
      (∀ u ∈ Icc a (a + W.controls.safeIntervalLength), H.Ready (A.test i).path u) →
        ∃ u ∈ Icc a (a + W.controls.safeIntervalLength), ∀ e, SafeColumn (E e i) H c u)
    (growth : ∀ e Q, Q.Refines (W.member e) → PacketLabelGrowth (A.withItems (W.items e)) (E e) Q (G e Q))
    {far : RateThreshold m} (common : CommonFar A far)
    (good : ∀ e i (u : ℝ), (A.test i).geometry.commonStart < u → ForwardTarget A far i u →
      GoodWindows (A.test i) W.controls.collarWindowConstant
        (Icc (u - W.controls.safeIntervalLength) (u + W.controls.safeIntervalLength))
        (packetRealSourcePath (A.test i)) (Good (seed e i).lift) u → SafeColumn (E e i) H c u) :
    ListReply W A L cuts seed G Good :=
  listReplyWithin_of_points (width := W.controls.safeIntervalLength) rooms order E lifts agree commonH points
    transitions rule live rules columns growth common good

#print axioms listReplyWithin_of_points_withPrecisions
#print axioms listReplyWithin_of_points
#print axioms listReply_of_points

end Hilbert16.CleanRoom.ScaleLoss
