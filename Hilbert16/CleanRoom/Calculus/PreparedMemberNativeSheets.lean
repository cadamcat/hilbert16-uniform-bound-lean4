import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.CleanRoom.Calculus.PreparedSheetReference
import Hilbert16.CleanRoom.Calculus.PreparedRoomWindowSheetsFromNative
import Hilbert16.CleanRoom.Calculus.RoomFamilySheetOrder
/-! # The recorded roots on the literal reading family

The longer prepared interval supplies the roots and their comparison
germs at the original band points. The member uses the same roots at
its requested lower order.
Source: `03-separation.tex:91–147`;
`04-calculus.tex:46–77,795–869,927–1004`.
-/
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

end Hilbert16.CleanRoom.SheetGraph
