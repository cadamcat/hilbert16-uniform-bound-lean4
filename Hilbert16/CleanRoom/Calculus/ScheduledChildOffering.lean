import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PrefixLimits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartFrame
import Hilbert16.CleanRoom.Calculus.LeftSlackBlocks
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticAdmittedLiteralCleanup
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralReference
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLiteralTrialCover
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.ScheduledChildCut
import Hilbert16.CleanRoom.Calculus.ScheduledChildOffer
import Hilbert16.CleanRoom.Calculus.ScheduledChildReference
import Hilbert16.CleanRoom.Calculus.ScheduledChildWindow
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedFringe
import Hilbert16.CleanRoom.Calculus.ScheduledDeletedValue
import Hilbert16.CleanRoom.Calculus.ScheduledFrameLead
import Hilbert16.CleanRoom.Calculus.ScheduledGapOrders
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceStarts
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.RequestRooms.AngularRooms
/-! # A common marked estimate at every smaller reading angle

The covering family uses fixed positive join angles. Its jet
orders and lead may depend on the word. The smaller target
angles and ordinary room are independent of this choice.
Source: `03-separation.tex:91–147,1335–1354`, `04-calculus.tex:46–77,494–537,795–869`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open JointGrowth JointGrowth.ReserveDraft.PreparedListAnswerData PositiveAnalytic

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart K} {D : PacketData C}
  {d : DeletedChild C} {rate : ℝ} {w : List (ComplexDerivativeSlot (n + k))}
  {O : OrdinaryRoom n b} {cap : Fin m → ℝ} {near : Set (ComplexSpace n)}

def DeletedChild.Offering (d : DeletedChild C) (V : ServedChart K) (O : OrdinaryRoom n b)
    (cap : Fin m → ℝ) (rate : ℝ) (w : List (ComplexDerivativeSlot (n + k))) : Prop :=
  ∃ (B : ℕ) (lead credit : ℝ), 0 ≤ lead ∧ 0 ≤ credit ∧
    ∀ back : ℝ, ∃ Q : ChildCut m k b,
      Q.working.ordinary = O ∧ Q.working.jetOrder ≤ B ∧ Q.working.taylorOrder ≤ B ∧
      Q.reserve ≤ credit ∧ Q.working.maximumJoinEpsilon = cap ∧ back < Q.working.backstep ∧
      d.Offer V Q w rate lead

def childZone (V : ServedChart K) (near : Set (ComplexSpace n)) (O : OrdinaryRoom n b) :=
  (near ∩ O.larger) ∩ {z | (fun j => (z j).re) ∈ V.chart.ordinaryDomain}

set_option maxHeartbeats 3700000 in
theorem DeletedChild.Offering.atPower (offers : d.Offering V O cap rate w)
    {p power : ℝ} (low : 2 < p) (high : p < V.power)
    (background : C.background = V.chart.background) (logarithm : C.logarithm = V.chart.logarithm)
    (carried : CarriedOn D V.chart power) (limit : V.power ≤ power)
    {seq : FlagSequence F} (sat : Saturated seq) (opened : IsOpen near) {depth : RayDepth V.chart}
    {ceiling : Fin m → ℝ} (positive : ∀ j, 0 < ceiling j) (below : ∀ j, cap j ≤ ceiling j)
    (classAt : ∀ B : ℕ, ∃ jets : ℕ, ∀ Q : PacketRequest m n k b,
      Q.jetOrder ≤ B → Q.taylorOrder ≤ B → (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
      WindowServesRoomsWith V.chart V.mark V.order V.power near depth jets Q) :
    ∃ (J : ℕ) (side : ℝ → ℝ) (lead : ℝ), 0 ≤ lead ∧
      d.UniformJet (V.atPower p low high.le) (childZone V near O) (fun j => cap j / 4) rate w J side lead := by
  obtain ⟨B, lead, credit, lead0, credit0, select⟩ := offers
  obtain ⟨jets, service⟩ := classAt B
  obtain ⟨step, step0, frame⟩ := frameLeadAtOrders (PacketRequest.empty (m := m) (k := k) O)
    (area := near ∩ O.larger) inter_subset_right inter_subset_left positive service
  let span := max step (lead + credit) + 1
  let total := span + step + 2
  have early : step < span := (le_max_left _ _).trans_lt (lt_add_one _)
  have span0 := step0.trans_lt early
  have pos : 0 ≤ total := by unfold total; positivity
  have long : span + step + 1 < total := by unfold total; linarith
  choose Q ordinary jet taylor reserve angles back offer using fun x => select (x + total)
  choose side paid using fun x =>
    frame ((Q x).working.familyAdmission (Q x).reserve (Q x).nonnegative) (jet x) (taylor x)
      (fun j => (congrFun (angles x) j).le.trans (below j))
  refine ⟨max jets (V.order + 2), side, total, pos, ?_⟩
  intro R W gaps pay inside small jHigh tHigh weight _ ι A seed out hard within powers marks rates tests reference
  obtain ⟨angular, carries, ⟨P⟩⟩ := reference.literal pos
  have op : IsOpen (childZone V near O) :=
    (opened.inter O.larger_open).inter (V.chart.ordinaryDomain_open.preimage
      (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)))
  obtain ⟨trial, covers, trialIn⟩ := exists_literalTrialRoom_of_compact W.ordinary op inside
  have fitsOrder : V.order ≤ W.taylorOrder - 2 := by omega
  have order : W.taylorOrder - 2 + 2 = W.taylorOrder := Nat.sub_add_cancel (by omega)
  obtain ⟨control⟩ := carries.taylor
  have control' : OrdinaryTaylorControl A (W.taylorOrder - 2 + 2) := by rwa [order]
  obtain ⟨base, κ, member, X, baseCommon, box, cover, start, slow, domain, ray, input⟩ :=
    literalTrialCover_inRoom (D := V.chart) (order := V.order) (near := near) (room := O.larger)
      trial trialIn sat V.level_nonneg V.region pos span0 step0 long _ fitsOrder A
      (fun x hx => covers (subset_closure hx)) carries.references control' P
  let x := W.backstep
  have inWorking : X.box ⊆ (Q x).working.ordinary.larger := by rw [ordinary]; exact box
  have fast : max lead 0 + (Q x).reserve < span := by
    rw [max_eq_left lead0]
    exact ((add_le_add_right (reserve x) lead).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have join (l) : 4 * W.maximumJoinEpsilon l ≤ (Q x).working.maximumJoinEpsilon l := by
    rw [angles]
    linarith [small l]
  have held {I : Type} {L : ControlledPacketTests F b
      ((Q x).working.familyAdmission (Q x).reserve (Q x).nonnegative) I}
      (h : ChartCarries V.chart V.power L) : D.carrier.Carries L :=
    carried.carries ⟨h.tuned, fun i => (h.side_power i).trans limit, h.references, h.taylor⟩
  obtain ⟨I, index, ref, X', reading, gate, common, place, inputs, refs, admitted, floor, late⟩ :=
    exists_reading_of_admittedLiteralWindowTrials (D := D) (prepared := Q x) A held P member X base baseCommon
      cover input span0.le step0 le_rfl early fast long (back x) start slow domain ray
      (LeftSlack.blockShape_of_saturated sat) (WindowServesRoomsAt.startsAt (paid x)) weight join ((le_max_left _ _).trans jHigh)
      ((le_max_left _ _).trans tHigh) high powers X.box_near inWorking
  exact DeletedChild.Offer.transfer (offer x) gaps pay rates tests marks background logarithm carried P index reading common
    (place d.sign d.band) inputs refs admitted floor late

#print axioms DeletedChild.Offering.atPower

end Hilbert16.CleanRoom.Route
