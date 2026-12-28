import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.OldMemberFrameSettings
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.SelectedColumnAnswer
import Hilbert16.CleanRoom.Calculus.SelectedOldMemberFrameClasses
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceItems
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
/-! # The common frame lead at the selected sweep order -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict frameCut) old g)

/-- Common room and lead for the two earlier trial services. -/
def PreparedOldMemberFrameService {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder : ℕ)
    (cap : Fin m → ℝ) (near : Set (ComplexSpace (n + q))) (jets : ℕ) (lead : ℝ) : Prop :=
  IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧ 0 ≤ lead ∧
      ∀ a : law.Answer, template.SameBeforeCeiling ((law.working a).controls.withItems template) →
        (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap j) →
        ∀ (reserve oldReserve sideFloor : ℝ) (reserve0 : 0 ≤ reserve) (old0 : 0 ≤ oldReserve)
          (paid : law.reserve a ≤ oldReserve),
          ∃ (sidePrimary sideColumns : ℝ),
            WindowServesRoomsAt V.chart V.mark order V.power near depth jets
              ((((law.working a).controls.forSweepOrder cleanupOrder).raiseSideWeight sideFloor).withBackstep
                ((law.working a).controls.backstep + reserve) (le_add_of_nonneg_right reserve0)) sidePrimary lead ∧
            ∀ {R : PacketRequest m n k b} {span step incoming : ℝ},
              R.backstep + span ≤ (law.working a).controls.backstep → span + oldReserve + step + 3 ≤ incoming →
              Nonempty (AdmittedSweepOrderedColumnService law a R near order jets sideColumns lead span step incoming)

/-- Choose the two earlier trials at the orders paid by the selected answer. -/
theorem preparedOldMemberFrameSettings_at_orders
    {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder : ℕ)
    (short : law.ShortWindows)
    (keyP keyE : PacketRequest m (n + q) k (Fin.append b u))
    {nearP nearE : Set (ComplexSpace (n + q))} {jetsP jetsE : ℕ} {leadP leadE : ℝ}
    (fitP : (template.forSweepOrder cleanupOrder).SameBeforeCeiling keyP)
    (fitE : (template.forSweepOrder 0).SameBeforeCeiling keyE)
    (openP : IsOpen nearP) (openE : IsOpen nearE)
    (germP : Blueprint.complexify (Fin.append b u) ∈ nearP)
    (germE : Blueprint.complexify (Fin.append b u) ∈ nearE)
    (leadP0 : 0 ≤ leadP)
    (serveP : ∀ R, keyP.SameBeforeCeiling R →
      (∀ j, R.maximumJoinEpsilon j ≤ keyP.maximumJoinEpsilon j) →
      ∃ side, WindowServesRoomsAt V.chart V.mark order V.power nearP depth jetsP R side leadP)
    (serveE : ∀ R, keyE.SameBeforeCeiling R →
      (∀ j, R.maximumJoinEpsilon j ≤ keyE.maximumJoinEpsilon j) →
      ∃ side, WindowServesRoomsAt V.chart V.mark order V.power nearE depth jetsE R side leadE) :
    PreparedOldMemberFrameService law (depth := depth) (order := order) template cleanupOrder
        (fun j => min (keyP.maximumJoinEpsilon j) (keyE.maximumJoinEpsilon j))
        (nearP ∩ nearE) (max jetsP jetsE) (max leadP leadE) := by
  let lead := max leadP leadE
  let jets := max jetsP jetsE
  refine ⟨openP.inter openE, ⟨germP, germE⟩,
    leadP0.trans (le_max_left _ _), ?_⟩
  intro a same angles reserve oldReserve sideFloor reserve0 old0 enoughOld
  let W := (law.working a).controls
  let Primary := ((W.forSweepOrder cleanupOrder).raiseSideWeight sideFloor).withBackstep
    (W.backstep + reserve) (le_add_of_nonneg_right reserve0)
  have equalSweep : W.forSweepOrder (law.good a).sweeps.order = W.forSweepOrder 0 := by
    obtain ⟨jet, taylor⟩ := short.orders a
    change (law.good a).sweeps.order ≤ W.jetOrder at jet
    change (law.good a).sweeps.order ≤ W.taylorOrder at taylor
    simp only [PacketRequest.forSweepOrder, max_eq_right (jet.trans (le_max_left _ _)),
      max_eq_right taylor, zero_max]
  let Earlier := replyReferenceRequest (W.forSweepOrder (law.good a).sweeps.order) oldReserve old0
  have sameP : keyP.SameBeforeCeiling (Primary.withItems template) :=
    fitP.symm.trans ((same.forSweepOrder cleanupOrder).trans
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have sameE : keyE.SameBeforeCeiling (Earlier.withItems template) :=
    fitE.symm.trans ((same.forSweepOrder 0).trans (by
      dsimp only [Earlier]
      rw [equalSweep]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
  obtain ⟨sideP, serveP⟩ := serveP (Primary.withItems template) sameP (fun j => (angles j).trans (min_le_left _ _))
  obtain ⟨sideE, serveE⟩ := serveE (Earlier.withItems template) sameE (fun j => (angles j).trans (min_le_right _ _))
  have readP : WindowServesRoomsAt V.chart V.mark order V.power nearP depth jetsP Primary sideP leadP :=
    WindowServesRoomsAt.removeItems (W := Primary) (I := template) serveP
  have readE : WindowServesRoomsAt V.chart V.mark order V.power nearE depth jetsE Earlier sideE leadE :=
    WindowServesRoomsAt.removeItems (W := Earlier) (I := template) serveE
  refine ⟨sideP, sideE,
    WindowServesRoomsAt.raiseJets (WindowServesRoomsAt.raiseLead readP (le_max_left _ _) inter_subset_left) (le_max_left _ _),
    ?_⟩
  intro R span step incoming anchored enough
  exact ⟨⟨oldReserve, enoughOld, old0, depth,
    WindowServesRoomsAt.raiseJets
      (WindowServesRoomsAt.raiseLead readE (le_max_right _ _) inter_subset_right) (le_max_right _ _),
    anchored, enough⟩⟩

/-- Choose the two earlier trials at the orders paid by the selected answer. -/
theorem preparedOldMemberFrameSettings_of_representatives
    {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder : ℕ)
    (short : law.ShortWindows)
    (keyP keyE : PacketRequest m (n + q) k (Fin.append b u))
    {nearP nearE : Set (ComplexSpace (n + q))} {jetsP jetsE : ℕ} {leadP leadE : ℝ}
    (fitP : (template.forSweepOrder cleanupOrder).SameBeforeCeiling keyP)
    (fitE : (template.forSweepOrder 0).SameBeforeCeiling keyE)
    (openP : IsOpen nearP) (openE : IsOpen nearE)
    (germP : Blueprint.complexify (Fin.append b u) ∈ nearP)
    (germE : Blueprint.complexify (Fin.append b u) ∈ nearE)
    (leadP0 : 0 ≤ leadP)
    (serveP : ∀ R, keyP.SameBeforeCeiling R →
      (∀ j, R.maximumJoinEpsilon j ≤ keyP.maximumJoinEpsilon j) →
      ∃ side, WindowServesRoomsAt V.chart V.mark order V.power nearP depth jetsP R side leadP)
    (serveE : ∀ R, keyE.SameBeforeCeiling R →
      (∀ j, R.maximumJoinEpsilon j ≤ keyE.maximumJoinEpsilon j) →
      ∃ side, WindowServesRoomsAt V.chart V.mark order V.power nearE depth jetsE R side leadE) :
    ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ) (lead : ℝ),
      PreparedOldMemberFrameService law (depth := depth) (order := order) template cleanupOrder
        (fun j => min (keyP.maximumJoinEpsilon j) (keyE.maximumJoinEpsilon j)) near jets lead :=
  ⟨nearP ∩ nearE, max jetsP jetsE, max leadP leadE,
    preparedOldMemberFrameSettings_at_orders law template cleanupOrder short keyP keyE
      fitP fitE openP openE germP germE leadP0 serveP serveE⟩

/-- Both earlier services use a common ceiling of the two working classes. -/
theorem exists_prepared_old_member_frame_settings {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder : ℕ)
    (short : law.ShortWindows)
    (classes : NativeWindowFrameClasses V.toWideChart V.mark order V.power depth) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace (n + q))) (jets : ℕ) (lead : ℝ),
      (∀ j, 0 < cap j) ∧
      PreparedOldMemberFrameService law (depth := depth) (order := order) template cleanupOrder
        cap near jets lead := by
  obtain ⟨keyP, nearP, jetsP, fitP, openP, germP, leadP, leadP0, serveP⟩ :=
    classes (template.forSweepOrder cleanupOrder)
  obtain ⟨keyE, nearE, jetsE, fitE, openE, germE, leadE, _, serveE⟩ := classes (template.forSweepOrder 0)
  obtain ⟨near, jets, lead, opened, germ, lead0, select⟩ :=
    preparedOldMemberFrameSettings_of_representatives law template cleanupOrder short keyP keyE
      fitP fitE openP openE germP germE leadP0 serveP serveE
  exact ⟨fun j => min (keyP.maximumJoinEpsilon j) (keyE.maximumJoinEpsilon j), near, jets, lead,
    fun j => lt_min (keyP.maximumJoinEpsilon_positive j) (keyE.maximumJoinEpsilon_positive j),
    opened, germ, lead0, select⟩

/-- A common frame ceiling applies to both earlier requests after the
working orders have been chosen. -/
theorem exists_prepared_old_member_frame_settings_at_common_ceiling
    {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder : ℕ)
    (short : law.ShortWindows) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u), (∀ j, R.maximumJoinEpsilon j ≤ cap j) →
      ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ), IsOpen near ∧
        Blueprint.complexify (Fin.append b u) ∈ near ∧
        WindowServesRoomsWith V.chart V.mark order V.power near depth jets R) :
    ∃ (near : Set (ComplexSpace (n + q))) (jets : ℕ) (lead : ℝ),
      PreparedOldMemberFrameService law (depth := depth) (order := order) template cleanupOrder
        cap near jets lead := by
  let atCap (R : PacketRequest m (n + q) k (Fin.append b u)) :=
    { R with maximumJoinEpsilon := cap, maximumJoinEpsilon_positive := positive }
  have same (R : PacketRequest m (n + q) k (Fin.append b u)) : R.SameBeforeCeiling (atCap R) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let keyP := atCap (template.forSweepOrder cleanupOrder)
  let keyE := atCap (template.forSweepOrder 0)
  obtain ⟨nearP, jetsP, openP, germP, leadP, leadP0, serveP⟩ := frame keyP (fun _ => le_rfl)
  obtain ⟨nearE, jetsE, openE, germE, leadE, _, serveE⟩ := frame keyE (fun _ => le_rfl)
  obtain ⟨near, jets, lead, opened, germ, lead0, select⟩ :=
    preparedOldMemberFrameSettings_of_representatives law template cleanupOrder short keyP keyE
      (same _) (same _) openP openE germP germE leadP0 serveP serveE
  exact ⟨near, jets, lead, opened, germ, lead0,
    fun a same below => select a same fun j => le_min (below j) (below j)⟩

/-- At a bounded old request, the two frame trials use the same fixed
reading order for all numerical controls of that order class.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,199–202`. -/
theorem preparedOldMemberFrameSettings_at_common_order
    {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder bound : ℕ)
    (jet : template.jetOrder ≤ bound) (taylor : template.taylorOrder ≤ bound)
    (short : law.ShortWindows) (cap : Fin m → ℝ) (positive : ∀ j, 0 < cap j)
    {near : Set (ComplexSpace (n + q))} {jets : ℕ}
    (opened : IsOpen near) (germ : Blueprint.complexify (Fin.append b u) ∈ near)
    (frame : ∀ R : PacketRequest m (n + q) k (Fin.append b u),
      R.jetOrder ≤ max cleanupOrder bound → R.taylorOrder ≤ max cleanupOrder bound →
      (∀ j, R.maximumJoinEpsilon j ≤ cap j) →
      WindowServesRoomsWith V.chart V.mark order V.power near depth jets R) :
    ∃ lead : ℝ, PreparedOldMemberFrameService law (depth := depth) (order := order) template cleanupOrder
      cap near jets lead := by
  let atCap (R : PacketRequest m (n + q) k (Fin.append b u)) :=
    { R with maximumJoinEpsilon := cap, maximumJoinEpsilon_positive := positive }
  have same (R : PacketRequest m (n + q) k (Fin.append b u)) : R.SameBeforeCeiling (atCap R) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have orders (N : ℕ) (le : N ≤ cleanupOrder) :
      (atCap (template.forSweepOrder N)).jetOrder ≤ max cleanupOrder bound ∧
      (atCap (template.forSweepOrder N)).taylorOrder ≤ max cleanupOrder bound :=
    ⟨max_le_max le (max_le jet taylor), max_le_max le taylor⟩
  let keyP := atCap (template.forSweepOrder cleanupOrder)
  let keyE := atCap (template.forSweepOrder 0)
  have p := orders cleanupOrder le_rfl
  have e := orders 0 (Nat.zero_le _)
  obtain ⟨leadP, leadP0, serveP⟩ := frame keyP p.1 p.2 (fun _ => le_rfl)
  obtain ⟨leadE, _, serveE⟩ := frame keyE e.1 e.2 (fun _ => le_rfl)
  refine ⟨max leadP leadE, ?_⟩
  simpa only [inter_self, max_self, min_self, keyP, keyE, atCap] using
    preparedOldMemberFrameSettings_at_orders law template cleanupOrder short keyP keyE
      (same _) (same _) opened opened germ germ leadP0 serveP serveE

#print axioms preparedOldMemberFrameSettings_at_common_order
#print axioms exists_prepared_old_member_frame_settings_at_common_ceiling
#print axioms exists_prepared_old_member_frame_settings

end Hilbert16.CleanRoom.Series
