import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClassDefs
import Hilbert16.CleanRoom.Calculus.NativeWindowFrameClasses
import Hilbert16.CleanRoom.Calculus.NestedContours
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceTrialOrder
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The two earlier frame classes of a solved member

The primary class pays the cleanup orders, and the paired class pays the
orders of the answer's old sweeps. Both serve at the original angles under
their common ceiling. Source: `03-separation.tex:91–112,142–172`;
`04-calculus.tex:42–77,795–869,1077–1086`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

/-- A trial with more jets can use the same service and tests. -/
theorem WindowServesRoomsAt.raiseJets
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    {order small large : ℕ} {power side lead : ℝ} {near : Set (ComplexSpace n)}
    {depth : RayDepth C} {W : PacketRequest m n k b}
    (h : WindowServesRoomsAt C mark order power near depth small W side lead) (needed : small ≤ large) :
    WindowServesRoomsAt C mark order power near depth large W side lead := by
  intro n₁ b₁ R₁ ι A sides joins jet taylor angular explicit inner less powers window X inside fit starts
  exact h A sides joins (needed.trans jet) (needed.trans taylor) angular explicit inner less powers X inside fit starts

end Hilbert16.CleanRoom.JointGrowth

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : ListAnswers (V.restrict frameCut) old g) (a : law.Answer)

set_option quotPrecheck false in
local notation "Working" => (law.working a).controls
set_option quotPrecheck false in
local notation "Sweep" => (Working).forSweepOrder (law.good a).sweeps.order

variable {reserve oldReserve sideFloor : ℝ} (reserve0 : 0 ≤ reserve) (old0 : 0 ≤ oldReserve)
  (cleanupOrder : ℕ)

set_option quotPrecheck false in
local notation "High" => (Working).forSweepOrder cleanupOrder

set_option quotPrecheck false in
local notation "Primary" => ((High).raiseSideWeight sideFloor).withBackstep
  ((Working).backstep + reserve) (le_add_of_nonneg_right reserve0)
set_option quotPrecheck false in
local notation "Columns" => (Working).withBackstep ((Working).backstep + oldReserve)
  (le_add_of_nonneg_right old0)
set_option quotPrecheck false in
local notation "EarlierSweep" => (Sweep).withBackstep ((Working).backstep + oldReserve)
  (le_add_of_nonneg_right old0)

/-- The selected frame classes serve the primary and high-order paired
strips on one common neighbourhood and at one common lead. The latter
supplies the old reply on the literal working request. -/
theorem exists_selected_old_member_trials_atCleanupAndSweepOrders
    {keyPrimary keySweep : PacketRequest m (n + q) k (Fin.append b u)}
    {nearPrimary nearSweep : Set (ComplexSpace (n + q))} {depth : RayDepth V.chart}
    {order J jetsPrimary jetsSweep : ℕ} (orderLe : order ≤ J)
    (servePrimary : WindowServesRoomsWith V.chart V.mark order V.power nearPrimary depth jetsPrimary keyPrimary)
    (serveSweep : WindowServesRoomsWith V.chart V.mark order V.power nearSweep depth jetsSweep keySweep)
    (same : keyPrimary.SameBeforeCeiling High) (sameSweep : keySweep.SameBeforeCeiling Sweep)
    (angles : ∀ j, (Working).maximumJoinEpsilon j ≤ keyPrimary.maximumJoinEpsilon j)
    (anglesSweep : ∀ j, (Working).maximumJoinEpsilon j ≤ keySweep.maximumJoinEpsilon j)
    (fitColumn : (Working).Refines (Columns)) :
    ∃ (lead : ℝ), 0 ≤ lead ∧ ∃ (sidePrimary sideColumns : ℝ),
      WindowServesRoomsAt V.chart V.mark J V.power (nearPrimary ∩ nearSweep) depth (max jetsPrimary jetsSweep) (Primary) sidePrimary lead ∧
      ∀ {R : PacketRequest m n k b} {span step incoming : ℝ},
        R.backstep + span ≤ (Working).backstep → span + oldReserve + step + 3 ≤ incoming →
        Nonempty (SweepOrderedColumnService law R (nearPrimary ∩ nearSweep) J (max jetsPrimary jetsSweep) sideColumns lead span step incoming a) := by
  obtain ⟨leadPrimary, leadPrimary0, atPrimary⟩ := servePrimary.raiseTrialOrder orderLe
  obtain ⟨leadSweep, _, atSweep⟩ := serveSweep.raiseTrialOrder orderLe
  have primaryClass : (High).SameBeforeCeiling (Primary) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have sweepClass : (Sweep).SameBeforeCeiling (EarlierSweep) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨sidePrimary, readPrimary⟩ := atPrimary (Primary) (same.trans primaryClass) angles
  obtain ⟨sideColumns, readColumns⟩ := atSweep (EarlierSweep) (sameSweep.trans sweepClass) anglesSweep
  refine ⟨max leadPrimary leadSweep, leadPrimary0.trans (le_max_left _ _), sidePrimary, sideColumns,
    WindowServesRoomsAt.raiseJets (readPrimary.raiseLead (le_max_left _ _) inter_subset_left) (le_max_left _ _), ?_⟩
  intro R span step incoming anchored enough
  exact ⟨⟨oldReserve, old0, depth, fitColumn,
    WindowServesRoomsAt.raiseJets (readColumns.raiseLead (le_max_right _ _) inter_subset_right) (le_max_right _ _),
    anchored, enough, fun E angular carries =>
      law.repliesOnTrials_of_carried (ControlledPacketTests.InAngularRooms.of_refines fitColumn (fun _ => rfl) angular)
        (CarriedFamily.weaken carries fitColumn (fun _ => rfl))⟩⟩

/-- The selected old answer has two native frame representatives and
one positive ceiling for using both of them at its original angles. -/
theorem exists_old_member_frame_classes {depth : RayDepth V.chart} {order : ℕ}
    (classes : NativeWindowFrameClasses V.toWideChart V.mark order V.power depth) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace (n + q))) (jets : ℕ),
      (∀ j, 0 < cap j) ∧ IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧
      ((∀ j, (Working).maximumJoinEpsilon j ≤ cap j) →
      ∀ (reserve oldReserve sideFloor : ℝ) (reserve0 : 0 ≤ reserve) (old0 : 0 ≤ oldReserve)
        (fitColumn : (Working).Refines ((Working).withBackstep ((Working).backstep + oldReserve)
          (le_add_of_nonneg_right old0))),
        ∃ (lead : ℝ), 0 ≤ lead ∧ ∃ (sidePrimary sideColumns : ℝ),
          WindowServesRoomsAt V.chart V.mark order V.power near depth jets (((High).raiseSideWeight sideFloor).withBackstep
            ((Working).backstep + reserve) (le_add_of_nonneg_right reserve0)) sidePrimary lead ∧
          ∀ {R : PacketRequest m n k b} {span step incoming : ℝ},
            R.backstep + span ≤ (Working).backstep → span + oldReserve + step + 3 ≤ incoming →
            Nonempty (SweepOrderedColumnService law R near order jets sideColumns lead span step incoming a)) := by
  obtain ⟨keyPrimary, roomPrimary, jPrimary, keyP, openP, germP, serveP⟩ := classes High
  obtain ⟨keySweep, roomSweep, jSweep, keyS, openS, germS, serveS⟩ := classes Sweep
  let cap (j : Fin m) := min (keyPrimary.maximumJoinEpsilon j) (keySweep.maximumJoinEpsilon j)
  refine ⟨cap, roomPrimary ∩ roomSweep, max jPrimary jSweep,
    fun j => lt_min (keyPrimary.maximumJoinEpsilon_positive j) (keySweep.maximumJoinEpsilon_positive j),
    openP.inter openS, ⟨germP, germS⟩, ?_⟩
  intro angles reserve oldReserve sideFloor reserve0 old0 fitColumn
  exact exists_selected_old_member_trials_atCleanupAndSweepOrders law a reserve0 old0 cleanupOrder
    le_rfl serveP serveS keyP.symm keyS.symm (fun j => (angles j).trans (min_le_left _ _))
    (fun j => (angles j).trans (min_le_right _ _)) fitColumn

#print axioms exists_selected_old_member_trials_atCleanupAndSweepOrders
#print axioms exists_old_member_frame_classes

end Hilbert16.CleanRoom.Series
