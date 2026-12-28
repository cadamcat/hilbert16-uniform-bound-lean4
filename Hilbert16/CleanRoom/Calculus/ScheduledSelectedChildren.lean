import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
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
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.PointStrips
import Hilbert16.CleanRoom.Calculus.PreparedWindowComparisonAtCut
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildResponse
import Hilbert16.CleanRoom.Calculus.ScheduledChildSelection
import Hilbert16.CleanRoom.Calculus.ScheduledChildTargets
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGapAssembly
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.ScheduledGapProfile
import Hilbert16.CleanRoom.Calculus.ScheduledGapReply
import Hilbert16.CleanRoom.Calculus.ScheduledGapService
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledSideReserve
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.OrdinaryPacketPackages.Affine.Words
import Hilbert16.RequestRooms.AngularRooms
/-! # The common second trials at the scalar gap cuts

Select the gap transitions on all bands before the derivative
order. The scalar answer carries a marked reply at the very
same earlier admission. Only a finite bound on the two orders
and on the reserve is needed to place the second trials.
Source: `03-separation.tex:91–147,191–205,1335–1354`,
`04-calculus.tex:34–77,494–537,839–869,971–1004`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {K C : PacketCore Tag F n b} {R W : PacketRequest m n k b}
  {V : ServedChart C} {Y : Fin v → FrameAtom C} {g : Fin v → PacketRequest m n k b → ℝ}
  {D : PreparedListAnswerData V Y g} {E : PacketData K} {G : PacketRequest m n k b → ℝ}
  {rate lead reserve : ℝ} {pos : 0 ≤ reserve}

theorem GapChildrenAt.reply (children : GapChildrenAt K V R W rate lead reserve pos)
    (carried : CarriedOn E V.chart V.power) {cuts : WorkingCuts K W}
    (read : ∀ (ι : Type) (B : ControlledPacketTests F b (W.familyAdmission reserve pos) ι),
        B.InAngularRooms → ChartCarries V.chart V.power B →
        let A := B.weaken (W.refines_familyAdmission pos) rfl
        ∀ seed : ∀ i, PacketFlagEvaluation K (A.test i), ScalarReplyWithCutoffs A cuts seed G 0 0) :
    ChildJetReply E V.mark ⟨W, reserve, pos⟩ R rate lead := by
  intro ι A seed hard within admitted marks rates
  obtain ⟨_, ⟨ref⟩⟩ := admitted.2.2
  let B : ControlledPacketTests F b (W.familyAdmission reserve pos) ι := ref.reference
  have same (i) : A.test i = (B.test i).weaken (W.refines_familyAdmission pos) := ref.reads i
  have held : ChartCarries V.chart V.power B := by
    obtain ⟨room, background, power⟩ := carried
    unfold ChartCarries
    rw [← room, ← background, ← power]
    exact ref.admitted.2
  obtain ⟨O, tests, keeps, _, _, far, common, targets, _⟩ :=
    gapReplyAtTests (V := V) read B A seed same ref.admitted.1 held
  exact ⟨O, keeps, children B A seed same ref.admitted.1 held within marks rates O tests ⟨far, common, targets⟩⟩

set_option maxHeartbeats 2600000 in
theorem UniformFloors.secondTrials (full : D.UniformFloors)
    (shape : ∀ e R Q, R.SameGrowthShape Q → g e R = g e Q)
    (e : Fin v) (data : PacketData (Y e).core) (carried : CarriedOn data V.chart V.power)
    (children : GapChildren (Y e).core V) :
    ∃ rate, 0 < rate ∧ CommonChildSelections data V.mark rate := by
  obtain ⟨area, cap, rate, opened, centre, pos, rate0, child⟩ := children
  obtain ⟨U, upper, openU, inU, upper0, orders⟩ := full.gapOrders e ∅
  let ceiling j := min (cap j) (upper j)
  have low j : 0 < ceiling j := lt_min (pos j) (upper0 j)
  obtain ⟨d, hd, fits⟩ := Metric.isOpen_iff.mp (opened.inter openU) _ ⟨centre, inU⟩
  let O := concentricRoom b (ρ := d / 4) (by linarith)
  have sub : closure O.larger ⊆ area ∩ U := by
    refine Metric.closure_ball_subset_closedBall.trans ((Metric.closedBall_subset_ball ?_).trans fits)
    linarith
  refine ⟨rate, rate0, O.larger, ceiling, O.larger_open,
    O.closure_inside (subset_closure O.contains_germ), ?_⟩
  intro N
  obtain ⟨needed, lead, side, lead0, estimates⟩ := child N
  obtain ⟨B, r, posR, chooseAt⟩ := orders N needed
  let base := (windowWordRequest m k b N needed 0 Finset.univ low).withRoom O
  let model := gapProfile base base B
  let r₀ := (B : ℝ) + lead
  have room0 : 0 ≤ r₀ := by unfold r₀; positivity
  refine ⟨model, Subset.rfl, lead, r₀, lead0, room0, low, ?_⟩
  intro back angles positive below
  obtain ⟨x, on, _, jet, taylor, credit, _, room, _, safe, _, _, choice⟩ := chooseAt back 0
  let Z := ((D.working x).member e).lowerAngles angles positive
  have inside : O.larger ⊆ ((D.working x).member e).ordinary.larger :=
    ((subset_closure.trans sub).trans inter_subset_right).trans room.ge
  obtain ⟨refines, fixed⟩ := choice positive (fun j => (below j).trans (min_le_right _ _))
  let R := (windowWordRequest m k b N needed back Finset.univ positive).withRoom O
  let Q : ChildCut m k b := ⟨(Z.withRoom O).raiseSideWeight (side Z.backstep), r₀, room0⟩
  have pay : (gapInventory (Y e).core R).Refines Q.working :=
    (refines.onOrdinaryRoom O).trans (PacketRequest.growthExtension_raiseSideWeight _ _).refines
  have decay : GapChildrenAt (Y e).core V R Q.working rate lead Q.reserve Q.nonnegative :=
    estimates le_rfl back positive (fun j => (below j).trans (min_le_left _ _)) O (sub.trans inter_subset_left)
      Q.working pay rfl fixed safe (le_max_right _ _) _ _ (le_add_of_nonneg_left (Nat.cast_nonneg B))
  obtain ⟨_, reply⟩ := gapCutoffsWithReserve (D := D) shape e x on O inside positive (side Z.backstep)
    room0 (credit.trans (le_add_of_nonneg_right lead0))
  have late : back < R.backstep := (lt_add_one _).trans_le (le_max_right _ _)
  exact ⟨Q, R, ⟨rfl, jet.trans (le_max_left _ _), taylor.trans (le_max_right _ _)⟩,
    le_rfl, congrFun fixed, late.trans_le (refines_iff.mp pay).1.backstep, Finset.Subset.rfl,
    decay.reply carried reply⟩

#print axioms GapChildrenAt.reply
#print axioms UniformFloors.secondTrials

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedListAnswerData
