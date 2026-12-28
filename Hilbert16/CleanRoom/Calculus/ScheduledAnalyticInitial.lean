import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.CompletedRawTaylorTree
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticListRule
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticPreparedAppend
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticReplyInputs
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticSettledContour
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticAnswer
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticData
import Hilbert16.CleanRoom.Calculus.ScheduledAnalyticWindows
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.ScheduledSettledFloors
import Hilbert16.CleanRoom.Calculus.ScheduledTrackedWindows
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.CleanRoom.Tools.JointLawOwnMember
import Hilbert16.CleanRoom.Tools.JointLawReplyDemandParts
/-! # The initial inventory of an analytic append

Close the output request and fix the probes for its Taylor words.
The probe order and neighborhood are included in the old request,
so the old class fixes the working order and precision before any
retained angle is selected.
Source: `03-separation.tex:91–112,142–172,191–205`,
`04-calculus.tex:34–77,407–432,494–537,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation)
open Hilbert16.AnalyticOperations.OrdinaryData (completedAnalyticPacketTree)

variable {Tag : Type} {m n k v s w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {T : PacketTuple C s} {coeff : ∀ i, ZeroCoefficientData (T.core i)}
  {Y : Fin v → FrameAtom C} {V : ServedChart C} {G : Fin v → PacketRequest m n k b → ℝ}
  (c₀ : Fin v) (input : Fin s → Fin v) (H : RegularOperation T coeff) (rm : Room T H.domain)
  (S : PreparedListAnswerData V Y G) (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q)
  (place : Fin w → Option (Fin v))

local notation "settled" => S.settle shape

def probeOrders (bound : ℕ) (Q : PacketRequest m n k b) : PacketRequest m n k b :=
  { Q with jetOrder := max Q.jetOrder bound, taylorOrder := max Q.taylorOrder bound }

theorem probeOrders_later (bound : ℕ) (Q : PacketRequest m n k b) :
    LaterRequestExtension Q (probeOrders bound Q) :=
  ⟨⟨subset_rfl, subset_rfl, subset_rfl, fun _ h => h, le_rfl, fun _ => le_rfl, fun _ h => h,
    subset_rfl, le_max_left _ _, le_max_left _ _, le_rfl, subset_rfl, subset_rfl, fun _ h => h⟩,
    fun _ _ => le_rfl, fun _ h => h, le_rfl, le_rfl, fun _ h fresh => (fresh h).elim, fun _ h _ => h⟩

theorem probeOrders_before (bound : ℕ) {Q Q' : PacketRequest m n k b} (same : Q.SameBeforeCeiling Q') :
    (probeOrders bound Q).SameBeforeCeiling (probeOrders bound Q') :=
  ⟨same.labels, same.retainedJoins, same.domainUses, same.derivatives, same.transitions, same.normalizations,
    congrArg (fun order => max order bound) same.jetOrder, congrArg (fun order => max order bound) same.taylorOrder,
    same.angularBufferPowers, same.safeIntervalLength, same.collarWindowConstant, same.ordinary,
    same.ordinaryDomainRequirements⟩

theorem initialItems_later (Q : PacketRequest m n k b) (room : OrdinaryRoom n b)
    (small : room.smaller ⊆ Q.ordinary.smaller) (large : room.larger ⊆ Q.ordinary.larger)
    (W : PacketRequest m n k b)
    (advance : LaterRequestExtension (memberRequest T (completedAnalyticPacketTree H)
      (analyticInitialItems (Y := Y) H rm Q room)) W) :
    LaterRequestExtension Q (W.withItems (analyticInitialItems (Y := Y) H rm Q room)) := by
  let base := closeDemands (fun x => (Y x).core) Q
  let J := analyticInitialItems (Y := Y) H rm Q room
  have payBase : PaysFiniteRequest Q base :=
    pays_iff.mpr ⟨⟨⟨subset_rfl, le_rfl, fun _ => le_rfl, le_rfl, le_rfl, le_rfl, subset_rfl, subset_rfl⟩,
      fun _ h => h, le_rfl, le_rfl⟩, demands_closeDemands (fun x => (Y x).core) Q⟩
  have fit : PaysFiniteRequest ((analyticClosure H rm).next base) J :=
    ⟨refines_withRoom (PacketRequest.refines_refl _) small large, fun _ h => h, le_rfl, le_rfl⟩
  have pay := (payBase.trans ((analyticClosure H rm).next_pays base)).trans fit
  have main := (pays_iff.mp ((pay.trans (memberRequest_pays T (completedAnalyticPacketTree H) J)).trans
    (pays_of_later advance))).1
  have items := (pays_iff.mp pay).2
  have c := main.controls
  exact later_iff.mpr ⟨⟨⟨⟨c.joins, c.side, c.angle, c.jet, c.taylor, c.backstep, c.smaller, c.larger⟩,
    main.buffers, main.safe, main.collar⟩, advance.2.1⟩,
    ⟨⟨items.labels, items.words, items.uses, items.transitions, items.normalizations, items.named⟩,
      fun _ present fresh => (fresh present).elim, fun _ present _ => present⟩⟩

set_option maxHeartbeats 4200000 in
theorem scheduledAnalyticInitialSelection (floors : S.UniformFloors)
    {good : PacketRequest m n k b → Prop} (windows : TrackedWindows c₀ input H rm V G good) (R : PacketRequest m n k b) :
    ∃ (ceiling : Fin m → ℝ) (room : Set (ComplexSpace n)) (limit : ℕ) (model : PacketRequest m n k b)
      (credit r : ℝ), (∀ j, 0 < ceiling j) ∧ IsOpen room ∧ Blueprint.complexify b ∈ room ∧ 0 ≤ credit ∧ 0 < r ∧
      ∀ Q, R.SameBeforeCeiling Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ (A : ScheduledAnalyticAnswer (settled) w) (W : PacketRequest m n k b),
          ScheduledAnalyticAnswer.On c₀ input H rm (settled) place A univ ∧
          (∀ e, (A.working (settled)).member e = W) ∧ LaterRequestExtension Q W ∧
          W.retainedJoins = Q.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ limit ∧ W.taylorOrder ≤ limit ∧ model.SameBeforeCeiling W ∧
          A.reserve (settled) ≤ credit ∧ A.floor = r ∧
          (∀ e, good ((A.working (settled)).member e)) := by
  let next := analyticClosure H rm
  let close := closeDemands fun x => (Y x).core
  let key := analyticInitialItems (Y := Y) H rm R R.ordinary
  obtain ⟨zone, cap, bound, reserve, reserve0, opened, centre, pos, use⟩ := windows R key
  obtain ⟨fit, sm, lg, fits⟩ := exists_fittingRoom (core H rm) (next.next (close R)) R.ordinary
  obtain ⟨box, sm', lg', inside⟩ := exists_roomWithin fit (opened.mem_nhds centre)
  let items := fun Q => analyticInitialItems (Y := Y) H rm Q box
  let ask := fun Q => probeOrders bound (memberRequest T (completedAnalyticPacketTree H) (items Q))
  obtain ⟨cls, r, r0, serve⟩ := floors.initial (ask R)
  refine ⟨fun j => min (cls.ceiling j) (cap j), cls.room, cls.orderBound, cls.model.withItems (items R),
    max 1 (max cls.reserveBound reserve), r, fun j => lt_min (cls.ceiling_positive j) (pos j),
    cls.room_open, cls.room_contains, zero_le_one.trans (le_max_left _ _), r0, ?_⟩
  intro Q same under
  have closed := next.next_before (closeDemands_before (fun x => (Y x).core) same)
  have fixed : (items R).SameBeforeCeiling (items Q) := closed.withRoom box
  have before : (ask R).SameBeforeCeiling (ask Q) :=
    probeOrders_before bound (memberRequest_before T (completedAnalyticPacketTree H) fixed)
  obtain ⟨a, old, on, common, advance, joins, wide, jet, taylor, model, credit, floor⟩ :=
    serve (ask Q) before (fun j hj => (under j hj).trans (min_le_left _ _))
  let O := (S.working a).controls
  have atFrame : LaterRequestExtension (ask Q) ((S.working a).member c₀) := (common c₀).symm ▸ advance
  have c := (refines_iff.mp atFrame.1).1
  have controls : ControlsIn (ask Q) O :=
    ⟨c.joins, c.side, c.angle, c.jet, c.taylor, c.backstep, c.smaller, c.larger⟩
  have retained : O.retainedJoins = Q.retainedJoins :=
    (congrArg PacketRequest.retainedJoins (common c₀)).trans joins
  have held (j) (hj : j ∈ O.retainedJoins) : O.maximumJoinEpsilon j ≤ cap j :=
    (controls.angle j).trans ((under j (retained ▸ hj)).trans (min_le_right _ _))
  have keys : key.SameListItems (items Q) :=
    ⟨fixed.labels, fixed.retainedJoins, fixed.domainUses, fixed.transitions, fixed.normalizations,
      fixed.ordinaryDomainRequirements⟩
  obtain ⟨side, angle, positive, fitNew⟩ := use O (items Q) (retained.trans same.retainedJoins)
    keys fixed.derivatives held ((le_max_right _ _).trans controls.jet) ((le_max_right _ _).trans controls.taylor)
    ((closure_mono controls.larger).trans inside)
  let a' : PreparedListAnswerData.Settlement S := ⟨a, side, angle, positive⟩
  let A : ScheduledAnalyticAnswer (settled) w := ⟨a', fun _ => items Q, reserve, reserve0, r, r0⟩
  let W := settledControls old side angle positive
  have all (x) : ((settled).working a').member x = W :=
    congrArg (fun X => settledControls X side angle positive) (common x)
  have full : (settled).FullFloor a' univ r r0 :=
    PreparedListAnswerData.FullFloor.settle shape a' (floor False.elim)
  have later : LaterRequestExtension (memberRequest T (completedAnalyticPacketTree H) (items Q)) W :=
    laterExtension_trans (probeOrders_later bound _) (laterExtension_trans advance
      (settledContour_later old side angle positive))
  have fitted : FitsAll (core H rm) box (items Q) :=
    fits.demands (closure_mono lg') closed.labels.subset
      (fun _ h => closed.domainUses ▸ h) (fun _ h => closed.transitions ▸ h)
  have data := analyticInitialData_of_selected c₀ input H rm (settled) place Q box a' W all later.1 fitted
  have active : ScheduledAnalyticAnswer.On c₀ input H rm (settled) place A univ :=
    ⟨S.on_subset a univ _ (subset_univ _) on, full.mono (subset_univ _),
      fun e _ => ⟨(data e).1, (data e).2, fun _ => fitNew.1⟩⟩
  refine ⟨A, W.withItems (items Q), active, ?_, ?_, joins, wide, jet, taylor, ?_,
    max_le_max le_rfl (max_le_max credit le_rfl), rfl, fun _ => fitNew.2⟩
  · intro e
    exact congrArg (fun X => X.withItems (items Q)) (all c₀)
  · exact initialItems_later (Y := Y) H rm Q box (same.ordinary.symm ▸ sm'.trans sm)
      (same.ordinary.symm ▸ lg'.trans lg) W later
  · exact ⟨fixed.labels, model.retainedJoins, fixed.domainUses, fixed.derivatives, fixed.transitions,
      fixed.normalizations, model.jetOrder, model.taylorOrder, model.angularBufferPowers,
      model.safeIntervalLength, model.collarWindowConstant, model.ordinary, fixed.ordinaryDomainRequirements⟩

#print axioms initialItems_later
#print axioms scheduledAnalyticInitialSelection

variable (free : rm.free = C.freeDomain)
  (isContext : (Y c₀).core = C) (isInput : ∀ e, (Y (input e)).core = T.core e)
  (ordinary : C.ordinaryDomain ⊆ rm.ordinary)
  (marks : ∀ e, TerminalMarksFree (T.core e).toPacketAtlas)
  (backgrounds : ∀ e l, TerminalMarksFree ((T.core e).backgroundAtlas l))
  (positive : ∀ e, (T.core e).tree.array.IsPositive)

local notation "dataAt" => scheduledAnalyticData c₀ input H rm free (settled) place
  isContext isInput ordinary marks backgrounds positive

set_option maxHeartbeats 2600000 in
theorem scheduledAnalyticInitial (floors : S.UniformFloors)
    (windows : AnalyticWindows c₀ input H rm V G) (R : PacketRequest m n k b) :
    ∃ (cls : ScheduledInitialClass (dataAt) R) (r : ℝ) (pos : 0 < r),
      cls.SelectsWhen False (fun a => (dataAt).FullFloor a univ r pos) := by
  obtain ⟨ceiling, room, bound, model, credit, r, cap, opened, centre, nonneg, r0, serve⟩ :=
    scheduledAnalyticInitialSelection c₀ input H rm S shape place floors windows.tracked R
  let cls : ScheduledInitialClass (dataAt) R :=
    ⟨ceiling, cap, room, opened, centre, bound, model, credit, nonneg, by
      intro Q same under
      obtain ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve, _⟩ := serve Q same under
      exact ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve⟩⟩
  refine ⟨cls, min r 1 / 2, half_pos (lt_min r0 one_pos), ?_⟩
  intro Q same under
  obtain ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve, floor, _⟩ := serve Q same under
  refine ⟨a, W, on, common, advance, joins, wide, jet, taylor, fixed, reserve, fun _ => ?_⟩
  subst r
  exact scheduledAnalyticData_floor c₀ input H rm free (settled) place isContext isInput ordinary
    marks backgrounds positive a univ

#print axioms scheduledAnalyticInitial

end Hilbert16.CleanRoom.PositiveAnalytic
