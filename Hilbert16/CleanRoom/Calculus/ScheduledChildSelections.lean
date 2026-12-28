import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.BranchTubes
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.FarReads
import Hilbert16.CleanRoom.Calculus.GapDemands
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PositiveAngularCore
import Hilbert16.CleanRoom.Calculus.PositiveCutChildren
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildMargin
import Hilbert16.CleanRoom.Calculus.ScheduledChildOffer
import Hilbert16.CleanRoom.Calculus.ScheduledChildOfferReply
import Hilbert16.CleanRoom.Calculus.ScheduledChildOffering
import Hilbert16.CleanRoom.Calculus.ScheduledChildPriorWords
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedJets
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledEarlierChildren
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGapCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledGapDomains
import Hilbert16.CleanRoom.Calculus.ScheduledGapNormalized
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSideReserve
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeLimit
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.Retest.FormalArray
/-! # Selecting the covering estimates at all orders

Announce the child on its whole band. Use one fixed positive
angle on the resulting box, below the bounds for earlier children
and the frame. The order and side costs are then paid for each
requested word.
Source: `03-separation.tex:91–147,191–205,1335–1374`,
`04-calculus.tex:34–77,494–537,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages
open JointGrowth JointGrowth.ReserveDraft JointGrowth.ReserveDraft.PreparedListAnswerData Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K}
  {Y : Fin v → FrameAtom K} {g : Fin v → PacketRequest m n k b → ℝ}
  {D : PreparedListAnswerData V Y g}

theorem DeletedChild.commonMargin (d : DeletedChild C) :
    ∃ η, d.Margin η ∧ ∀ R : PacketRequest m n k b,
      R.transitions = gapTransitionList Finset.univ → GapMargin C R η := by
  obtain ⟨a, ha⟩ := d.margin
  let R₀ := windowWordRequest m k b 0 0 0 Finset.univ (angles := fun _ => 1) (fun _ => one_pos)
  obtain ⟨t, ht, margin⟩ := exists_cut_margin (sourceCleanupCut C R₀)
  refine ⟨min a t, ⟨lt_min ha.1 ht, ?_, ?_⟩, ?_⟩
  · linarith [ha.2.1, min_le_left a t]
  · intro x child after
    linarith [ha.2.2 x child after, min_le_left a t]
  intro R same tr h zero x hx
  have old : tr ∈ R₀.transitions := by rw [same] at h; exact h
  obtain ⟨left, right⟩ := margin tr old zero x hx
  exact ⟨fun pos => by linarith [left pos, min_le_right a t],
    fun above => by linarith [right above, min_le_right a t]⟩

set_option maxHeartbeats 3700000 in
theorem childOfferings (full : D.UniformFloors)
    (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q) (e : Fin v)
    (data : PacketData (Y e).core) (positive : (Y e).core.tree.array.IsPositive)
    (read : AtlasFarReads V.chart (Y e).core.toPacketAtlas)
    (d : DeletedChild (Y e).core) (prior : ∀ f : DeletedChild (Y e).core, f.Prior d → f.AllWords V)
    {ceiling : Fin m → ℝ} (pos : ∀ j, 0 < ceiling j) :
    ∃ (O : OrdinaryRoom n b) (cap : Fin m → ℝ) (rate : ℝ),
      (∀ j, 0 < cap j) ∧ (∀ j, cap j ≤ ceiling j) ∧ 0 < rate ∧
      ∀ w, d.Offering V O cap rate w := by
  classical
  let C := (Y e).core
  let label := (d.sign, PacketLabel.child d.band 0 d.exponent)
  obtain ⟨area, upper, openA, inA, upper0, orders⟩ := full.gapOrders e {label}
  obtain ⟨U, cap, r, openU, inU, cap0, r0, previous⟩ := DeletedChild.priorWords prior
  obtain ⟨Z, openZ, inZ, domains⟩ := gapDomains data positive
  let angle j := min (min (cap j) (gapAngle C r j)) (min (upper j) (ceiling j))
  have angle0 (j) : 0 < angle j := lt_min (lt_min (cap0 j) (gapAngle_pos r0 j)) (lt_min (upper0 j) (pos j))
  obtain ⟨δ, δ0, fit⟩ := Metric.isOpen_iff.mp ((openA.inter openU).inter openZ) _ ⟨⟨inA, inU⟩, inZ⟩
  let O := concentricRoom b (ρ := δ / 4) (by linarith)
  have sub : closure O.larger ⊆ (area ∩ U) ∩ Z := by
    refine Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball ?_).trans fit)
    linarith
  have old := sub.trans inter_subset_right
  have allowed : GapDomains C (closure O.larger) :=
    ⟨fun s => old.trans (domains.coefficients s), fun _ h => domains.agree (old h),
      fun s j π a zero child small last => old.trans (domains.terminal s j π a zero child small last)⟩
  obtain ⟨η, distance, margin⟩ := d.commonMargin
  let ε := angle d.band
  have low : 0 < ε := angle0 _
  refine ⟨O, angle, η * collarFraction ε / 16, angle0, fun j => (min_le_right _ _).trans (min_le_right _ _),
    div_pos (mul_pos distance.1 (collarFraction_pos low)) (by norm_num), ?_⟩
  intro w
  let N := w.length
  obtain ⟨J, floor, lead, lead0, jets⟩ := previous N
  obtain ⟨B, r', p', chooseAt⟩ := orders N J
  let credit := (B : ℝ) + lead
  have nonneg : 0 ≤ credit := by unfold credit; positivity
  refine ⟨B, lead + wedgeDelay m + 5, credit, by linarith [wedgeDelay_nonneg m], nonneg, ?_⟩
  intro back
  let R := (windowWordRequest m k b N J back Finset.univ angle0).withRoom O
  let price := g e (gapInventory C R)
  obtain ⟨x, on, _, jet, taylor, reserve, _, room, _, safe, wide, listed, choice⟩ := chooseAt back 0
  let T := ((D.working x).member e).lowerAngles angle angle0
  let weight := max (floor T.backstep) (2 * (price + 1) / η)
  let W := (T.withRoom O).raiseSideWeight weight
  have included : O.larger ⊆ ((D.working x).member e).ordinary.larger :=
    ((subset_closure.trans sub).trans (inter_subset_left.trans inter_subset_left)).trans room.ge
  obtain ⟨refines, fixed⟩ := choice angle0 (fun j => (min_le_right _ _).trans (min_le_left _ _))
  have pay : (gapInventory C R).Refines W :=
    (refines.onOrdinaryRoom O).trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines
  have asked := (refines_iff.mp pay).1
  have late : back < R.backstep := (lt_add_one _).trans_le (le_max_right _ _)
  have gaps : GapTransitionsAtBands R := fun s j =>
    wordRequest_gaps (m := m) (k := k) (c := b) (N := N) (β := back)
      (held := Finset.univ) angle0 s j (Finset.mem_univ _)
  have empty : [] ∈ R.derivatives := mem_wordsUpTo.mpr (Nat.zero_le _)
  have active : label ∈ W.labels := listed (Finset.mem_singleton_self _)
  have enough : weight ≤ W.minimumSideWeight := le_max_right _ _
  have small (j) : W.maximumJoinEpsilon j ≤ gapAngle C r j :=
    (congrFun fixed j).le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have below (j) : W.maximumJoinEpsilon j ≤ cap j :=
    (congrFun fixed j).le.trans ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨cuts, reply⟩ := gapCutoffsWithReserve (D := D) shape e x on O included angle0 weight
    nonneg (reserve.trans (le_add_of_nonneg_right lead0))
  refine ⟨⟨W, credit, nonneg⟩, rfl, jet, taylor, le_rfl, fixed, late.trans_le asked.backstep, ?_⟩
  exact DeletedChild.PriorWords.offer jets ⟨data.regime⟩ read positive allowed (sub.trans (inter_subset_left.trans inter_subset_right))
    pay active safe wide (fun _ h => gapTransition_budget h) gaps empty Finset.Subset.rfl (margin R rfl)
    distance asked.jet asked.taylor (le_of_max_le_right enough) (le_of_max_le_left enough) r0 small below
    lead0 (le_add_of_nonneg_left (Nat.cast_nonneg B)) low (congrFun fixed d.band).ge reply
    w (mem_wordsUpTo.mpr le_rfl)

#print axioms DeletedChild.commonMargin
#print axioms childOfferings

end Hilbert16.CleanRoom.Route
