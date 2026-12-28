import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.PreparedBefore
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.PreparedBeforeReserve
import Hilbert16.CleanRoom.Calculus.PreparedReferenceData
import Hilbert16.CleanRoom.Calculus.PreparedReferenceReserve
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSheetsFromNative
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSolvedGaps
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.RoomFamily
import Hilbert16.CleanRoom.Calculus.RoomFamilySheetOrder
import Hilbert16.CleanRoom.Calculus.RoomFamilySheets
import Hilbert16.CleanRoom.Calculus.SheetGraph
import Hilbert16.CleanRoom.Calculus.WideSquare
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedContinuation
import Hilbert16.RequestRooms.AngularRooms
/-! # The recorded roots on the literal reading family

The longer prepared interval supplies the roots and their comparison
germs at the original band points. The member uses the same roots at
its requested lower order.
Source: `03-separation.tex:91–147`;
`04-calculus.tex:46–77,795–869,927–1004`.
-/
set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.SheetGraph

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : WideChart S.context} {X : WideSquare S V} {L : OrdinaryImplicitLimit P} {weight : ℝ}

/-- The sheet schedule uses its own reserve inside the common earlier
interval of the old trials. Shortening that interval to its requested
length preserves the literal reading and the fringe. -/
theorem prepared_member_sheets_of_reference (G : SheetGraph X L weight) (σ : G.SheetRoom)
    {Qold : PacketRequest m (n + q) k (Fin.append b u)} {N broad order : ℕ}
    {cut : ℝ} {room room' : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets : ℕ}
    {ρ ρ' lead lead' reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (native : G.PreparedRoomWindowSheetsAtCutWithReference σ Qold N broad cut room side join jets ρ lead reserve nonnegative)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {incoming : ℝ} {incoming0 : 0 ≤ incoming} (long : PreparedSheetReference A incoming incoming0)
    (enough : reserve ≤ incoming)
    (sideWeight : side ≤ R.minimumSideWeight) (ownAngle : ∀ j, R.maximumJoinEpsilon j ≤ join j)
    (oldAngle : ∀ j, 4 * R.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder)
    (same : R.backstep = cut) (backstep : R.backstep ≤ Qold.backstep)
    (sub : room' ⊆ room) (orderLe : order ≤ N) (radius : ρ' ≤ ρ) (later : lead ≤ lead')
    (family : G.RoomFamily σ A) (box : RoomBox σ R room') :
    ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
      RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag room' A
        weight G.sidePower N broad order ρ' broadRadius C p lead' := by
  let D := long.smallerReserve nonnegative enough
  have fitBox : RoomBox σ R room := fun x h => ⟨sub (box x h).1, (box x h).2⟩
  obtain ⟨r, C, p, r0, C0, p0, sheets⟩ :=
    native A D sideWeight ownAngle oldAngle jet taylor same backstep family fitBox
  exact ⟨r, C, p, r0, C0, p0, sheets.restrictRead sub orderLe radius later⟩

/-- The sheet schedule uses its own reserve inside the common earlier
interval of the old trials. Shortening that interval to its requested
length preserves the literal reading and the fringe. -/
theorem prepared_member_sheets_of_reserve (G : SheetGraph X L weight) (σ : G.SheetRoom)
    {Qold : PacketRequest m (n + q) k (Fin.append b u)} {N broad order : ℕ}
    {cut : ℝ} {room room' : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets : ℕ}
    {ρ ρ' lead lead' reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (native : G.PreparedRoomWindowSheetsAtCut σ Qold N broad cut room side join jets ρ lead reserve nonnegative)
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    {incoming : ℝ} {incoming0 : 0 ≤ incoming} (long : PreparedBeforeData A incoming incoming0)
    (enough : reserve ≤ incoming)
    (fit : R.Refines (R.withBackstep (R.backstep + incoming) (le_add_of_nonneg_right incoming0)))
    (literal : ∀ i, A.test i = (long.reference.test i).weaken fit)
    (sideWeight : side ≤ R.minimumSideWeight) (ownAngle : ∀ j, R.maximumJoinEpsilon j ≤ join j)
    (oldAngle : ∀ j, 4 * R.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder)
    (same : R.backstep = cut) (backstep : R.backstep + incoming < Qold.backstep)
    (sub : room' ⊆ room) (orderLe : order ≤ N) (radius : ρ' ≤ ρ) (later : lead ≤ lead')
    (family : G.RoomFamily σ A) (box : RoomBox σ R room') :
    ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
      RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag room' A
        weight G.sidePower N broad order ρ' broadRadius C p lead' := by
  let D := long.smallerReserve nonnegative enough
  let reads := Hilbert16.PackageProofs.ZeroRootTargetFamilies.RetainedStateClosure.refines_withBackstep
    R (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)
  have short (i : ι) : A.test i = (D.reference.test i).weaken reads :=
    long.toPreparedReferenceData.smallerReserve_literal nonnegative enough fit reads literal i
  have terminal (i : ι) (sign : Bool) (j : Fin m) :
      ((A.test i).geometry.room sign j).fringe ⊆ ((D.reference.test i).geometry.room sign j).fringe :=
    D.toPreparedReferenceData.fringe_of_literal reads short i sign j
  have fitBox : RoomBox σ R room := fun x h => ⟨sub (box x h).1, (box x h).2⟩
  have time : R.backstep + reserve < Qold.backstep := by linarith
  obtain ⟨r, C, p, r0, C0, p0, sheets⟩ :=
    native A D sideWeight ownAngle oldAngle jet taylor same time family D.angular D.sidePower
      (fun i sign j _ => terminal i sign j) fitBox
  exact ⟨r, C, p, r0, C0, p0, sheets.restrictRead sub orderLe radius later⟩

/-- The prepared native roots apply to the literal restriction of an
earlier family, with no change to the requested point or its fringe. -/
theorem prepared_member_sheets_of_literal (G : SheetGraph X L weight) (σ : G.SheetRoom)
    {Qold : PacketRequest m (n + q) k (Fin.append b u)} {N broad order : ℕ}
    {cut : ℝ} {room room' : Set (Space n)} {side : ℝ} {join : Fin m → ℝ} {jets : ℕ}
    {ρ ρ' lead lead' reserve : ℝ} (nonnegative : 0 ≤ reserve)
    (native : G.PreparedRoomWindowSheetsAtCut σ Qold N broad cut room side join jets ρ lead reserve nonnegative)
    {R : PacketRequest m n k b} {ι : Type}
    (B : ControlledPacketTests F b (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)) ι)
    (fit : R.Refines (R.withBackstep (R.backstep + reserve) (le_add_of_nonneg_right nonnegative)))
    (angular : B.InAngularRooms)
    (explicit : ∀ i, ExplicitRulesTo (B.test i).path ((B.test i).workingAnchor - (R.backstep + reserve)))
    (floor : FloorAfterStarts B)
    (sideWeight : side ≤ R.minimumSideWeight) (ownAngle : ∀ j, R.maximumJoinEpsilon j ≤ join j)
    (oldAngle : ∀ j, 4 * R.maximumJoinEpsilon j ≤ Qold.maximumJoinEpsilon j)
    (jet : jets ≤ R.jetOrder) (taylor : jets ≤ R.taylorOrder)
    (same : R.backstep = cut) (backstep : R.backstep + reserve < Qold.backstep)
    (sub : room' ⊆ room) (orderLe : order ≤ N) (radius : ρ' ≤ ρ) (later : lead ≤ lead') :
    let A := B.weaken fit rfl
    G.RoomFamily σ A → RoomBox σ R room' →
    ∃ broadRadius C p : ℝ, 0 < broadRadius ∧ 0 < C ∧ 0 < p ∧
      RoomFamilySheets S σ.realDomain V.chart G.room G.wide G.centre G.old G.tag room' A
        weight G.sidePower N broad order ρ' broadRadius C p lead' := by
  intro A family box
  let D := PreparedBeforeData.ofRestriction nonnegative B fit rfl angular explicit floor
  exact G.prepared_member_sheets_of_reserve σ nonnegative native D le_rfl fit (fun _ => rfl)
    sideWeight ownAngle oldAngle jet taylor same backstep sub orderLe radius later family box

#print axioms prepared_member_sheets_of_reference
#print axioms prepared_member_sheets_of_reserve
#print axioms prepared_member_sheets_of_literal

end Hilbert16.CleanRoom.SheetGraph
