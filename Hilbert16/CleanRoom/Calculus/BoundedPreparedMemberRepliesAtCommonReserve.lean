import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.CoreSquare
import Hilbert16.CleanRoom.Calculus.FirstBandRoots
import Hilbert16.CleanRoom.Calculus.FittedPreparedMemberScheduleAtCompactCaller
import Hilbert16.CleanRoom.Calculus.FittedReservedMemberPay
import Hilbert16.CleanRoom.Calculus.ListedCleanupMember
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.OneRoomReads
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedCentralTrialData
import Hilbert16.CleanRoom.Calculus.PreparedOldMemberFrames
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.PreparedTrialSourceFloor
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomTrials
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledTrialImage
import Hilbert16.CleanRoom.Calculus.SelectedBoundedPreparedReplies
import Hilbert16.CleanRoom.Calculus.SelectedWindowEquationSchedule
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.SheetReads
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberAssembly
import Hilbert16.CleanRoom.Calculus.SolvedMemberChoices
import Hilbert16.CleanRoom.Calculus.SolvedRootRepresentative
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.Calculus.TerminalBounds
import Hilbert16.CleanRoom.Calculus.TestSheets
import Hilbert16.CleanRoom.Calculus.TrialControls
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowSheetService
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Bounded reading orders of the prepared solve trials -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom.JointGrowth
open Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag T₀ : Type} {m n n₀ k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q} {b₀ : Space n₀}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Xw : WideSquare S V.toWideChart} {L : OrdinaryImplicitLimit P} {weight : ℝ}
  {C₀ : PacketCore T₀ F n₀ b₀} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict frameCut) old g) (Gx : SheetGraph Xw L weight)
  {C' : PacketCore Gx.graph.Lift F n b} (X : SolvedMembers Gx.graph old C') (V' : ServedChart C')

set_option maxHeartbeats 850000 in
/-- The two frame trials use the angle ceiling of their bounded order
class. The other reading orders belong to the finite cleanup and root
preparations. Source: `04-calculus.tex:42–77,199–202,223–241,795–869`. -/
theorem exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower_of_cleanupAtlases_withReserveBound {T : Type}
    (classOf : PacketRequest m (n + q) k (Fin.append b u) → T)
    (classCap : ℕ → T → Fin m → ℝ) (classCap0 : ∀ N t j, 0 < classCap N t j)
    (short : law.ShortWindows) (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    (oldMark : Gx.old = V.mark) {order : ℕ} (orderLarge : m + 6 ≤ order)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ) (weight0 : 0 ≤ weight)
    {depth : RayDepth V.chart}
    (rootFrame : NativeWindowFrameClasses V.toWideChart Gx.old Gx.order Gx.power depth)
    (nativeRoots : ∀ words, NativeWindowEquationSelections S V.toWideChart Gx.old Gx.power words)
    (frameCap : ℕ → Fin m → ℝ) (frameCap0 : ∀ B j, 0 < frameCap B j)
    (sameCap : ∀ (N : ℕ) (Q : PacketRequest m (n + q) k (Fin.append b u)),
      classCap N (classOf Q) = frameCap (max N (max Q.jetOrder Q.taylorOrder)))
    (oldFrame : ∀ B : ℕ, ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧
      Blueprint.complexify (Fin.append b u) ∈ near ∧
      ∀ R : PacketRequest m (n + q) k (Fin.append b u), R.jetOrder ≤ B → R.taylorOrder ≤ B →
        (∀ j, R.maximumJoinEpsilon j ≤ frameCap B j) →
        WindowServesRoomsWith V.chart V.mark order V.power near depth jets R)
    {cleanPower : ℝ} (power : V.power < cleanPower)
    (cleanupFrame : NativeWindowFrameClasses V.toWideChart V.mark order cleanPower depth)
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (powerFit : V'.power ≤ Gx.outer)
    (less : V'.power < V.power)
    (markNames : V'.mark = fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
    (equations : Fin q → Fin v)
    (K : ∀ e, CleanupMember q (X.clean e) → PacketCore Tag F (n + q) (Fin.append b u))
    (atlas : ∀ e i, (K e i).toPacketAtlas = (i.core S (old e).core).toPacketAtlas)
    (D : ∀ e i, PacketData (K e i)) (supply : ∀ e i, RoomComplexPathSupply (K e i) (D e i))
    (nativeClean : ∀ e i, SelectedBoundedPreparedRepliesInClasses (D e i) (supply e i) V.mark)
    (reserveBounded : Prop)
    (nativeReserved : reserveBounded → ∀ e i, SelectedBoundedPreparedRepliesInReservedClasses (D e i) (supply e i) V.mark)
    (receipts : ∀ e i, DatumReceipts (D e i))
    (carried : ∀ e i (plan : PacketRequest m (n + q) k (Fin.append b u)) {ν : Type}
        (U : ControlledPacketTests F (Fin.append b u)
          (((D e i).plan plan).working.familyAdmission ((D e i).familyReserve plan)
            ((D e i).familyReserve_nonnegative plan)) ν),
      ChartCarries V.chart cleanPower U → (D e i).carrier.Carries U)
    (background : ∀ e i, (K e i).background = V.chart.background)
    (logarithm : ∀ e i, (K e i).logarithm = V.chart.logarithm)
    (ctx : Fin v) (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none) :
    PreparedCentralPreparationsWithRepliesAndReserveBy law (short := short) Gx X V'
      (fun _ Q => classOf Q) ρ equations ctx reserveBounded true
      (scheduled := scheduled) := by
  classical
  choose frameNear frameJets frameOpen frameGerm frame using oldFrame
  let ordersAt (N : ℕ) (Q : PacketRequest m (n + q) k (Fin.append b u)) :=
    max N (max Q.jetOrder Q.taylorOrder)
  intro e M Wi d
  let broad := Gx.order + 3
  let J := order + broad + Gx.centre.broad + d + 6
  have orders : order + 3 ≤ J := by dsimp [J]; omega
  have rootOrder : broad < J + 3 := by dsimp [J]; omega
  have deep : Gx.centre.broad < J + 3 := by dsimp [J]; omega
  have rootWord : d + 1 ≤ J + 3 := by dsimp [J]; omega
  let need := M.need (limitJacobian P) equations ctx (M.paidSymbolSet (limitJacobian P))
    (M.paidSymbolSet_free (limitJacobian P)) (M.paidSymbolSet_band (limitJacobian P)) Wi d
  have native := Gx.preparedMemberSchedule_onFixedDomains law oldMark short one anchors orders
    rootOrder orderLarge (show Gx.order + 3 ≤ broad from le_rfl) deep rootWord ρ0 seams weight0
    rootFrame nativeRoots
    power cleanupFrame V' slot powerFit less markNames e equations need (K e) (atlas e)
    (D e) (supply e) (nativeClean e) reserveBounded (fun h => nativeReserved h e) (receipts e) (fun i Q {ν} U => carried e i Q (ν := ν) U)
    (background e) (logarithm e) scheduled
  obtain ⟨N, baseJets, fixed, cleanupNear, cleanupRoom, fixedRoom, fixed0, fixedOpen,
    fixedGerm, cleanupDomains, select⟩ := native
  let bound (B : ℕ) := max baseJets ((Finset.range (max N B + 1)).sup frameJets)
  let cap (t : T) (j : Fin m) := min (classCap N t j) (fixed j)
  have cap0 (t : T) (j : Fin m) : 0 < cap t j := lt_min (classCap0 N t j) (fixed0 j)
  refine ⟨cap, bound, cap0, fun t j => (cap0 t j).le, ?_⟩
  intro B
  let oldBase := Blueprint.complexify (Fin.append b u)
  let oldRealPart : ComplexSpace (n + q) → Space (n + q) := fun z j => (z j).re
  have realContinuous : Continuous oldRealPart :=
    continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j)
  let frameRoom := ⋂ t : Fin (max N B + 1), frameNear t.val
  let fixedAmbient := ((frameRoom ∩ ball oldBase ρ) ∩ oldRealPart ⁻¹' V.chart.ordinaryDomain) ∩
    ⋂ i, cleanupNear i ∩ (cleanupRoom i).larger
  have opened : IsOpen fixedAmbient :=
    (((isOpen_iInter_of_finite fun t : Fin (max N B + 1) => frameOpen t.val).inter isOpen_ball).inter
      (V.chart.ordinaryDomain_open.preimage realContinuous)).inter
        (isOpen_iInter_of_finite fun i => (cleanupDomains i).1.inter (cleanupRoom i).larger_open)
  have centre : oldBase ∈ fixedAmbient :=
    ⟨⟨⟨mem_iInter.mpr fun t : Fin (max N B + 1) => frameGerm t.val, mem_ball_self ρ0⟩, by
      simpa [oldRealPart, oldBase, Blueprint.complexify] using V.chart.ordinary_contains⟩,
      mem_iInter.mpr fun i => ⟨(cleanupDomains i).2,
        (cleanupRoom i).closure_inside (subset_closure (cleanupRoom i).contains_germ)⟩⟩
  obtain ⟨r, r0, small⟩ := Metric.isOpen_iff.mp opened oldBase centre
  let zone := fixedRoom ∩ (L.complexDomain ∩ L.complexInput ⁻¹' ball oldBase (r / 2))
  have zoneOpen : IsOpen zone := fixedOpen.inter
    (L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open isOpen_ball)
  have zoneGerm : Blueprint.complexify b ∈ zone := by
    refine ⟨fixedGerm, L.complex_contains, ?_⟩
    change L.complexInput (fun j => (b j : ℂ)) ∈ ball oldBase (r / 2)
    rw [L.reality b L.real_contains, L.real_base]
    exact mem_ball_self (by positivity)
  refine ⟨zone, zoneOpen, zoneGerm, empty_subset _, fun model => ?_⟩
  let key := ordersAt N model
  obtain ⟨lead, frames⟩ := preparedOldMemberFrameSettings_at_common_order law model N
    (max model.jetOrder model.taylorOrder) (le_max_left _ _) (le_max_right _ _) short
    (frameCap key) (frameCap0 key) (frameOpen key) (frameGerm key) (frame key)
  obtain ⟨jets, ambient, reserveLimit, exactRoom, _, _, jetOrder, graphNear, reserveMono, reserve0, read⟩ :=
    select model _ _ _ _ frames
  obtain ⟨s, s0, ballFit⟩ := Metric.isOpen_iff.mp (frameOpen key) oldBase (frameGerm key)
  let radius := if key ≤ max N B then r else min r s
  have radius0 : 0 < radius := by unfold radius; split <;> positivity
  have fitR : ball oldBase radius ⊆ fixedAmbient := by
    apply Subset.trans _ small
    apply ball_subset_ball
    unfold radius
    split
    · exact le_rfl
    · exact min_le_left _ _
  have fitFrame : ball oldBase radius ⊆ frameNear key := by
    by_cases h : key ≤ max N B
    · exact fun _ hz => mem_iInter.mp (fitR hz).1.1.1 ⟨key, Nat.lt_succ_of_le h⟩
    · exact (ball_subset_ball (show radius ≤ s by rw [show radius = min r s from if_neg h]; exact min_le_right _ _)).trans ballFit
  let near := fixedRoom ∩ (L.complexDomain ∩ L.complexInput ⁻¹' ball oldBase (radius / 2))
  have nearOpen : IsOpen near := fixedOpen.inter
    (L.complex_analytic.continuousOn.isOpen_inter_preimage L.complex_open isOpen_ball)
  have nearGerm : Blueprint.complexify b ∈ near := by
    refine ⟨fixedGerm, L.complex_contains, ?_⟩
    change L.complexInput (fun j => (b j : ℂ)) ∈ ball oldBase (radius / 2)
    rw [L.reality b L.real_contains, L.real_base]
    exact mem_ball_self (by positivity)
  refine ⟨jets, near, reserveLimit, nearOpen, nearGerm, subset_univ _, ?_, ?_,
    fun t ht => graphNear t ht.1, False.elim, reserveMono, reserve0, ?_⟩
  · intro _ jet taylor
    have same : radius = r := if_pos (max_le_max le_rfl (max_le jet taylor))
    simp only [near, same, zone, subset_refl]
  · intro _ jet taylor
    have range : ordersAt N model ∈ Finset.range (max N B + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (max_le_max le_rfl (max_le jet taylor)))
    exact jetOrder.trans (max_le_max le_rfl (Finset.le_sup range))
  · intro a on same _ safe below _
    have capped := below
    simp only [cap, sameCap] at capped
    obtain ⟨reserve, side, enough, upper, reply⟩ := read a on same safe capped
    have hull (c : PacketRequest m n k b)
        (controls : TrialControls Gx.graph near (law.working a).controls side jets c) :
        closure (convexHull ℝ (L.complexInput '' closure c.ordinary.larger)) ⊆ ambient := by
      have imageFit : L.complexInput '' closure c.ordinary.larger ⊆ closedBall oldBase (radius / 2) := by
        rintro _ ⟨t, ht, rfl⟩
        exact ball_subset_closedBall (controls.close ht).2.2
      have hullFit := (closure_minimal (convexHull_min imageFit (convex_closedBall _ _)) isClosed_closedBall).trans
        (closedBall_subset_ball (show radius / 2 < radius by linarith))
      have image : GraphBoxFits Gx c (law.working a).controls := controls.room
      rw [exactRoom]
      intro z hz
      have h := fitR (hullFit hz)
      have old : z ∈ model.ordinary.larger := by
        rw [← same.ordinary]
        exact image.hull hz
      exact ⟨⟨⟨⟨fitFrame (hullFit hz), old⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
    let serve (c : PacketRequest m n k b)
        (controls : TrialControls Gx.graph near (law.working a).controls side jets c) :=
      reply c { controls with close := fun _ h => (controls.close h).1 } (hull c controls)
    cases scheduled with
    | none => exact ⟨reserve, side, enough, upper, serve⟩
    | some schedule =>
      intro trialPower precision
      exact ⟨reserve, side, enough, upper, fun c controls clock collar ι A angular carried admitted =>
        serve c controls clock collar ι A angular carried admitted trialPower precision⟩

/-- The selected working classes supply the bounded member replies. -/
theorem exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower_of_cleanupAtlases {T : Type}
    (classOf : PacketRequest m (n + q) k (Fin.append b u) → T)
    (classCap : ℕ → T → Fin m → ℝ) (classCap0 : ∀ N t j, 0 < classCap N t j)
    (short : law.ShortWindows) (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    (oldMark : Gx.old = V.mark) {order : ℕ} (orderLarge : m + 6 ≤ order)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ) (weight0 : 0 ≤ weight)
    {depth : RayDepth V.chart}
    (rootFrame : NativeWindowFrameClasses V.toWideChart Gx.old Gx.order Gx.power depth)
    (nativeRoots : ∀ words, NativeWindowEquationSelections S V.toWideChart Gx.old Gx.power words)
    (frameCap : ℕ → Fin m → ℝ) (frameCap0 : ∀ B j, 0 < frameCap B j)
    (sameCap : ∀ (N : ℕ) (Q : PacketRequest m (n + q) k (Fin.append b u)),
      classCap N (classOf Q) = frameCap (max N (max Q.jetOrder Q.taylorOrder)))
    (oldFrame : ∀ B : ℕ, ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧
      Blueprint.complexify (Fin.append b u) ∈ near ∧
      ∀ R : PacketRequest m (n + q) k (Fin.append b u), R.jetOrder ≤ B → R.taylorOrder ≤ B →
        (∀ j, R.maximumJoinEpsilon j ≤ frameCap B j) →
        WindowServesRoomsWith V.chart V.mark order V.power near depth jets R)
    {cleanPower : ℝ} (power : V.power < cleanPower)
    (cleanupFrame : NativeWindowFrameClasses V.toWideChart V.mark order cleanPower depth)
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (powerFit : V'.power ≤ Gx.outer)
    (less : V'.power < V.power)
    (markNames : V'.mark = fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
    (equations : Fin q → Fin v)
    (K : ∀ e, CleanupMember q (X.clean e) → PacketCore Tag F (n + q) (Fin.append b u))
    (atlas : ∀ e i, (K e i).toPacketAtlas = (i.core S (old e).core).toPacketAtlas)
    (D : ∀ e i, PacketData (K e i)) (supply : ∀ e i, RoomComplexPathSupply (K e i) (D e i))
    (nativeClean : ∀ e i, SelectedBoundedPreparedRepliesInClasses (D e i) (supply e i) V.mark)
    (receipts : ∀ e i, DatumReceipts (D e i))
    (carried : ∀ e i (plan : PacketRequest m (n + q) k (Fin.append b u)) {ν : Type}
        (U : ControlledPacketTests F (Fin.append b u)
          (((D e i).plan plan).working.familyAdmission ((D e i).familyReserve plan)
            ((D e i).familyReserve_nonnegative plan)) ν),
      ChartCarries V.chart cleanPower U → (D e i).carrier.Carries U)
    (background : ∀ e i, (K e i).background = V.chart.background)
    (logarithm : ∀ e i, (K e i).logarithm = V.chart.logarithm)
    (ctx : Fin v) (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none) :
    PreparedCentralPreparationsWithRepliesBy law (short := short) Gx X V' (fun _ Q => classOf Q) ρ equations ctx true
      (scheduled := scheduled) :=
  (exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower_of_cleanupAtlases_withReserveBound
    law Gx X V' classOf classCap classCap0 short one anchors oldMark orderLarge ρ0 seams weight0
    rootFrame nativeRoots frameCap frameCap0 sameCap oldFrame power cleanupFrame slot powerFit less markNames
    equations K atlas D supply nativeClean False False.elim receipts carried background logarithm ctx scheduled).toReplies

theorem exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower {T : Type}
    (classOf : PacketRequest m (n + q) k (Fin.append b u) → T)
    (classCap : ℕ → T → Fin m → ℝ) (classCap0 : ∀ N t j, 0 < classCap N t j)
    (short : law.ShortWindows) (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    (oldMark : Gx.old = V.mark) {order : ℕ} (orderLarge : m + 6 ≤ order)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ) (weight0 : 0 ≤ weight)
    {depth : RayDepth V.chart}
    (rootFrame : NativeWindowFrameClasses V.toWideChart Gx.old Gx.order Gx.power depth)
    (nativeRoots : ∀ words, NativeWindowEquationSelections S V.toWideChart Gx.old Gx.power words)
    (frameCap : ℕ → Fin m → ℝ) (frameCap0 : ∀ B j, 0 < frameCap B j)
    (sameCap : ∀ (N : ℕ) (Q : PacketRequest m (n + q) k (Fin.append b u)),
      classCap N (classOf Q) = frameCap (max N (max Q.jetOrder Q.taylorOrder)))
    (oldFrame : ∀ B : ℕ, ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧
      Blueprint.complexify (Fin.append b u) ∈ near ∧
      ∀ R : PacketRequest m (n + q) k (Fin.append b u), R.jetOrder ≤ B → R.taylorOrder ≤ B →
        (∀ j, R.maximumJoinEpsilon j ≤ frameCap B j) →
        WindowServesRoomsWith V.chart V.mark order V.power near depth jets R)
    {cleanPower : ℝ} (power : V.power < cleanPower)
    (cleanupFrame : NativeWindowFrameClasses V.toWideChart V.mark order cleanPower depth)
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (powerFit : V'.power ≤ Gx.outer)
    (less : V'.power < V.power)
    (markNames : V'.mark = fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
    (equations : Fin q → Fin v)
    (atlas : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (D : ∀ e, PacketData (old e).core)
    (supply : ∀ e, RoomComplexPathSupply (old e).core (D e))
    (nativeClean : ∀ e, e ∈ range equations ∨ X.clean e = true →
      SelectedBoundedPreparedRepliesInClasses (D e) (supply e) V.mark)
    (receipts : ∀ e, DatumReceipts (D e))
    (carried : ∀ e (plan : PacketRequest m (n + q) k (Fin.append b u)) {ν : Type}
        (U : ControlledPacketTests F (Fin.append b u)
          (((D e).plan plan).working.familyAdmission ((D e).familyReserve plan)
            ((D e).familyReserve_nonnegative plan)) ν),
      ChartCarries V.chart cleanPower U → (D e).carrier.Carries U)
    (background : ∀ e, (old e).core.background = V.chart.background)
    (logarithm : ∀ e, (old e).core.logarithm = V.chart.logarithm)
    (ctx : Fin v) (scheduled : Option (ScheduledReplyControls (V.restrict frameCut)) := none) :
    PreparedCentralPreparationsWithRepliesBy law (short := short) Gx X V' (fun _ Q => classOf Q) ρ equations ctx true
      (scheduled := scheduled) := by
  let index (e : Fin v) (i : CleanupMember q (X.clean e)) := i.oldIndex e equations
  have active (e : Fin v) (i : CleanupMember q (X.clean e)) : index e i ∈ range equations ∨ X.clean (index e i) = true := by
    obtain ⟨pick, chosen⟩ := i
    cases pick with
    | none => exact Or.inr (chosen rfl)
    | some r => exact Or.inl (mem_range_self r)
  exact exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower_of_cleanupAtlases law Gx X V' classOf classCap classCap0 short one anchors oldMark orderLarge ρ0 seams
    weight0 rootFrame nativeRoots frameCap frameCap0 sameCap oldFrame power cleanupFrame slot powerFit less markNames
    equations (fun e i => (old (index e i)).core) (fun e => CleanupMember.oldIndex_atlas e equations atlas)
    (fun e i => D (index e i)) (fun e i => supply (index e i))
    (fun e i => nativeClean (index e i) (active e i)) (fun e i => receipts (index e i))
    (fun e i Q {ν} U => carried (index e i) Q (ν := ν) U) (fun e i => background (index e i))
    (fun e i => logarithm (index e i)) ctx scheduled

/-- The two frame trials use the angle ceiling of their bounded order
class. The other reading orders belong to the finite cleanup and root
preparations. Source: `04-calculus.tex:42–77,199–202,223–241,795–869`. -/
theorem exists_boundedPreparedMemberRepliesAtCommonReserve_byClass {T : Type}
    (classOf : PacketRequest m (n + q) k (Fin.append b u) → T)
    (classCap : ℕ → T → Fin m → ℝ) (classCap0 : ∀ N t j, 0 < classCap N t j)
    (short : law.ShortWindows) (one : Xw.square.OneRoomReads) (anchors : PacketRegimeWitness C₀)
    (oldMark : Gx.old = V.mark) {order : ℕ} (orderLarge : m + 6 ≤ order)
    {ρ : ℝ} (ρ0 : 0 < ρ) (seams : LimitSeamsWithin P ρ) (weight0 : 0 ≤ weight)
    {depth : RayDepth V.chart}
    (rootFrame : NativeWindowFrameClasses V.toWideChart Gx.old Gx.order Gx.power depth)
    (nativeRoots : ∀ words, NativeWindowEquationSelections S V.toWideChart Gx.old Gx.power words)
    (frameCap : ℕ → Fin m → ℝ) (frameCap0 : ∀ B j, 0 < frameCap B j)
    (sameCap : ∀ (N : ℕ) (Q : PacketRequest m (n + q) k (Fin.append b u)),
      classCap N (classOf Q) = frameCap (max N (max Q.jetOrder Q.taylorOrder)))
    (oldFrame : ∀ B : ℕ, ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧
      Blueprint.complexify (Fin.append b u) ∈ near ∧
      ∀ R : PacketRequest m (n + q) k (Fin.append b u), R.jetOrder ≤ B → R.taylorOrder ≤ B →
        (∀ j, R.maximumJoinEpsilon j ≤ frameCap B j) →
        WindowServesRoomsWith V.chart V.mark order V.power near depth jets R)
    {cleanPower : ℝ} (power : V.power < cleanPower)
    (cleanupFrame : NativeWindowFrameClasses V.toWideChart V.mark order cleanPower depth)
    (less : Gx.outer < V.power)
    (slot : Gx.RoomSlot Gx.wideSheetRoom V'.chart) (powerFit : V'.power ≤ Gx.outer)
    (markNames : V'.mark = fun φ sign j => pathMark Gx.old S.context.firstBand φ sign j)
    (equations : Fin q → Fin v)
    (atlas : ∀ r, (old (equations r)).core.toPacketAtlas = (P.equation r).toPacketAtlas)
    (D : ∀ e, PacketData (old e).core)
    (supply : ∀ e, RoomComplexPathSupply (old e).core (D e))
    (nativeClean : ∀ e, e ∈ range equations ∨ X.clean e = true →
      SelectedBoundedPreparedRepliesInClasses (D e) (supply e) V.mark)
    (receipts : ∀ e, DatumReceipts (D e))
    (carried : ∀ e (plan : PacketRequest m (n + q) k (Fin.append b u)) {ν : Type}
        (U : ControlledPacketTests F (Fin.append b u)
          (((D e).plan plan).working.familyAdmission ((D e).familyReserve plan)
            ((D e).familyReserve_nonnegative plan)) ν),
      ChartCarries V.chart cleanPower U → (D e).carrier.Carries U)
    (background : ∀ e, (old e).core.background = V.chart.background)
    (logarithm : ∀ e, (old e).core.logarithm = V.chart.logarithm)
    (ctx : Fin v) :
    PreparedCentralPreparationsWithRepliesBy law (short := short) Gx X V' (fun _ Q => classOf Q) ρ equations ctx true :=
  exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower law Gx X V' classOf classCap classCap0
    short one anchors oldMark orderLarge ρ0 seams weight0 rootFrame nativeRoots frameCap frameCap0 sameCap oldFrame
    power cleanupFrame slot powerFit (powerFit.trans_lt less) markNames equations atlas D supply nativeClean receipts
    carried background logarithm ctx

#print axioms exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower_of_cleanupAtlases_withReserveBound
#print axioms exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower_of_cleanupAtlases
#print axioms exists_boundedPreparedMemberRepliesAtCommonReserve_byClass_belowOldPower
#print axioms exists_boundedPreparedMemberRepliesAtCommonReserve_byClass

end Hilbert16.CleanRoom.Series
