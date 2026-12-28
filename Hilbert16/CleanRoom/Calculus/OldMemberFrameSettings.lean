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
import Hilbert16.CleanRoom.Calculus.PairedSweepService
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RequestSweepOrder
import Hilbert16.CleanRoom.Calculus.ReservedWindowFrameLead
import Hilbert16.CleanRoom.Calculus.SelectedListTrialReply
import Hilbert16.CleanRoom.Calculus.SelectedOldMemberFrameClasses
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowServiceItems
import Hilbert16.CleanRoom.CurveSweeps
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.GoodSweeps
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # The common lead of the earlier solve trials

The two frame classes determine their common lead before the physical
reserve, side weight and controlled family are chosen.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,795–869`.
-/
set_option autoImplicit false
noncomputable section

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

/-- Increasing the two orders by the same sweep level preserves the
class before the angles. -/
theorem _root_.Hilbert16.Blueprint.PacketRequest.SameBeforeCeiling.forSweepOrder
    {R Q : PacketRequest m (n + q) k (Fin.append b u)} (same : R.SameBeforeCeiling Q) (d : ℕ) :
    (R.forSweepOrder d).SameBeforeCeiling (Q.forSweepOrder d) :=
  ⟨same.labels, same.retainedJoins, same.domainUses, same.derivatives, same.transitions, same.normalizations,
    congrArg₂ (fun jets taylor => max d (max jets taylor)) same.jetOrder same.taylorOrder,
    congrArg (max d) same.taylorOrder, same.angularBufferPowers, same.safeIntervalLength, same.collarWindowConstant,
    same.ordinary, same.ordinaryDomainRequirements⟩

/-- A fixed old request class and finite bounds for its trial orders
determine a single room, jet bound, lead and angle ceiling. The old
answer and its actual sweep order can then be chosen within that class.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,795–869`.
-/
theorem exists_old_member_frame_settings_of_controlClass {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder sweepBound : ℕ)
    (classes : NativeWindowFrameClasses V.toWideChart V.mark order V.power depth) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace (n + q))) (jets : ℕ) (lead : ℝ),
      (∀ j, 0 < cap j) ∧ IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧ 0 ≤ lead ∧
      ∀ a : law.Answer, template.SameBeforeCeiling ((law.working a).controls.withItems template) → (law.good a).sweeps.order ≤ sweepBound →
        (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap j) →
        ∀ (reserve oldReserve sideFloor : ℝ) (reserve0 : 0 ≤ reserve) (old0 : 0 ≤ oldReserve)
          (_fit : (law.working a).controls.Refines ((law.working a).controls.withBackstep ((law.working a).controls.backstep + oldReserve)
            (le_add_of_nonneg_right old0))),
          ∃ (sidePrimary sideColumns : ℝ),
            WindowServesRoomsAt V.chart V.mark order V.power near depth jets
              ((((law.working a).controls.forSweepOrder cleanupOrder).raiseSideWeight sideFloor).withBackstep
                ((law.working a).controls.backstep + reserve) (le_add_of_nonneg_right reserve0)) sidePrimary lead ∧
            ∀ {R : PacketRequest m n k b} {span step incoming : ℝ},
              R.backstep + span ≤ (law.working a).controls.backstep → span + oldReserve + step + 3 ≤ incoming →
              Nonempty (SweepOrderedColumnService law R near order jets sideColumns lead span step incoming a) := by
  classical
  obtain ⟨keyP, nearP, jetsP, fitP, openP, germP, serveP⟩ := classes (template.forSweepOrder cleanupOrder)
  obtain ⟨leadP, leadP0, atP⟩ := serveP
  choose keyS nearS jetsS fitS openS germS serveS using fun d : Fin (sweepBound + 1) =>
    classes (template.forSweepOrder d.val)
  choose leadS leadS0 atS using serveS
  have roomIndex : (Finset.univ : Finset (Fin (sweepBound + 1))).Nonempty :=
    ⟨0, Finset.mem_univ _⟩
  let capS (j : Fin m) := Finset.univ.inf' roomIndex (fun d => (keyS d).maximumJoinEpsilon j)
  let cap (j : Fin m) := min (keyP.maximumJoinEpsilon j) (capS j)
  let near := nearP ∩ ⋂ d, nearS d
  let jets := max jetsP (Finset.univ.sup jetsS)
  let lead := max leadP (∑ d, |leadS d|)
  have capS0 (j : Fin m) : 0 < capS j :=
    (Finset.lt_inf'_iff roomIndex).mpr fun d _ => (keyS d).maximumJoinEpsilon_positive j
  refine ⟨cap, near, jets, lead, fun j => lt_min (keyP.maximumJoinEpsilon_positive j) (capS0 j),
    openP.inter (isOpen_iInter_of_finite openS), ⟨germP, mem_iInter.mpr germS⟩,
    leadP0.trans (le_max_left _ _), ?_⟩
  intro a same sweepOrder angles reserve oldReserve sideFloor reserve0 old0 fitColumn
  let d : Fin (sweepBound + 1) := ⟨(law.good a).sweeps.order, Nat.lt_succ_of_le sweepOrder⟩
  let P := (((law.working a).controls.forSweepOrder cleanupOrder).raiseSideWeight sideFloor).withBackstep
    ((law.working a).controls.backstep + reserve) (le_add_of_nonneg_right reserve0)
  let E := ((law.working a).controls.forSweepOrder d.val).withBackstep ((law.working a).controls.backstep + oldReserve) (le_add_of_nonneg_right old0)
  have sameP : keyP.SameBeforeCeiling (P.withItems template) := fitP.symm.trans ((same.forSweepOrder cleanupOrder).trans
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have sameS : (keyS d).SameBeforeCeiling (E.withItems template) := (fitS d).symm.trans ((same.forSweepOrder d.val).trans
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have angleS (j : Fin m) : E.maximumJoinEpsilon j ≤ (keyS d).maximumJoinEpsilon j :=
    (angles j).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ d)))
  obtain ⟨sideP, serveP⟩ := atP (P.withItems template) sameP (fun j => (angles j).trans (min_le_left _ _))
  obtain ⟨sideS, serveS⟩ := atS d (E.withItems template) sameS angleS
  have leadS_le : leadS d ≤ lead := (le_abs_self _).trans
    ((Finset.single_le_sum (f := fun i => |leadS i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ d)).trans (le_max_right _ _))
  have jetsS_le : jetsS d ≤ jets := (Finset.le_sup (Finset.mem_univ d)).trans (le_max_right _ _)
  have sub : near ⊆ nearS d := fun _ h => mem_iInter.mp h.2 d
  have serveP' : WindowServesRoomsAt V.chart V.mark order V.power nearP depth jetsP P sideP leadP :=
    WindowServesRoomsAt.removeItems (W := P) (I := template) serveP
  have serveS' : WindowServesRoomsAt V.chart V.mark order V.power (nearS d) depth (jetsS d) E sideS (leadS d) :=
    WindowServesRoomsAt.removeItems (W := E) (I := template) serveS
  refine ⟨sideP, sideS,
    WindowServesRoomsAt.raiseJets (WindowServesRoomsAt.raiseLead serveP' (le_max_left _ _) inter_subset_left) (le_max_left _ _), ?_⟩
  intro R span step incoming anchored enough
  exact ⟨⟨oldReserve, old0, depth, fitColumn,
    WindowServesRoomsAt.raiseJets (WindowServesRoomsAt.raiseLead serveS' leadS_le sub) jetsS_le,
    anchored, enough, fun X angular carries =>
      law.repliesOnTrials_of_carried (ControlledPacketTests.InAngularRooms.of_refines fitColumn (fun _ => rfl) angular)
        (CarriedFamily.weaken carries fitColumn (fun _ => rfl))⟩⟩

/-- A fixed old request class and finite bounds for its trial orders
determine a single room, jet bound, lead and angle ceiling. The old
answer and its actual sweep order can then be chosen within that class.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,795–869`.
-/
theorem exists_old_member_frame_settings_of_class {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder sweepBound : ℕ)
    (classes : NativeWindowFrameClasses V.toWideChart V.mark order V.power depth) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace (n + q))) (jets : ℕ) (lead : ℝ),
      (∀ j, 0 < cap j) ∧ IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧ 0 ≤ lead ∧
      ∀ a : law.Answer, template.SameBeforeCeiling (law.working a).controls → (law.good a).sweeps.order ≤ sweepBound →
        (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap j) →
        ∀ (reserve oldReserve sideFloor : ℝ) (reserve0 : 0 ≤ reserve) (old0 : 0 ≤ oldReserve)
          (_fit : (law.working a).controls.Refines ((law.working a).controls.withBackstep ((law.working a).controls.backstep + oldReserve)
            (le_add_of_nonneg_right old0))),
          ∃ (sidePrimary sideColumns : ℝ),
            WindowServesRoomsAt V.chart V.mark order V.power near depth jets
              ((((law.working a).controls.forSweepOrder cleanupOrder).raiseSideWeight sideFloor).withBackstep
                ((law.working a).controls.backstep + reserve) (le_add_of_nonneg_right reserve0)) sidePrimary lead ∧
            ∀ {R : PacketRequest m n k b} {span step incoming : ℝ},
              R.backstep + span ≤ (law.working a).controls.backstep → span + oldReserve + step + 3 ≤ incoming →
              Nonempty (SweepOrderedColumnService law R near order jets sideColumns lead span step incoming a) := by
  obtain ⟨cap, near, jets, lead, positive, opened, germ, lead0, serve⟩ :=
    exists_old_member_frame_settings_of_controlClass law template cleanupOrder sweepBound classes
  refine ⟨cap, near, jets, lead, positive, opened, germ, lead0, fun a same => ?_⟩
  exact serve a ⟨rfl, same.retainedJoins, rfl, rfl, rfl, rfl, same.jetOrder, same.taylorOrder,
    same.angularBufferPowers, same.safeIntervalLength, same.collarWindowConstant, same.ordinary, rfl⟩

/-- The selected old frame classes have a common fixed lead for all
later choices of reserve and side weight at their original angles. -/
theorem exists_old_member_frame_settings {depth : RayDepth V.chart} {order : ℕ} (cleanupOrder : ℕ)
    (classes : NativeWindowFrameClasses V.toWideChart V.mark order V.power depth) :
    ∃ (cap : Fin m → ℝ) (near : Set (ComplexSpace (n + q))) (jets : ℕ) (lead : ℝ),
      (∀ j, 0 < cap j) ∧ IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧ 0 ≤ lead ∧
      ((∀ j, (Working).maximumJoinEpsilon j ≤ cap j) →
        ∀ (reserve oldReserve sideFloor : ℝ) (reserve0 : 0 ≤ reserve) (old0 : 0 ≤ oldReserve)
          (_fit : (Working).Refines ((Working).withBackstep ((Working).backstep + oldReserve)
            (le_add_of_nonneg_right old0))),
          ∃ (sidePrimary sideColumns : ℝ),
            WindowServesRoomsAt V.chart V.mark order V.power near depth jets
              ((((Working).forSweepOrder cleanupOrder).raiseSideWeight sideFloor).withBackstep
                ((Working).backstep + reserve) (le_add_of_nonneg_right reserve0)) sidePrimary lead ∧
            ∀ {R : PacketRequest m n k b} {span step incoming : ℝ},
              R.backstep + span ≤ (Working).backstep → span + oldReserve + step + 3 ≤ incoming →
              Nonempty (SweepOrderedColumnService law R near order jets sideColumns lead span step incoming a)) := by
  obtain ⟨cap, near, jets, lead, positive, opened, germ, lead0, read⟩ :=
    exists_old_member_frame_settings_of_class law (Working) cleanupOrder (law.good a).sweeps.order classes
  exact ⟨cap, near, jets, lead, positive, opened, germ, lead0, read a (PacketRequest.SameBeforeCeiling.refl _) le_rfl⟩

#print axioms exists_old_member_frame_settings_of_controlClass
#print axioms exists_old_member_frame_settings_of_class
#print axioms exists_old_member_frame_settings

end Hilbert16.CleanRoom.Series
