import Hilbert16.CleanRoom.Calculus.AngularRooms
import Hilbert16.CleanRoom.Calculus.TargetAngularAsked
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.RoomService
/-! # Angular reads with anchor-window Taylor control -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint JointGrowth

variable {Tag Tag' : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The uniform controlled-family data used by an angular read. The Taylor
control supplies the small jets on each fixed window about the path anchors.
Source: `02-flags.tex:288–336,581–634`; `04-calculus.tex:40–77,735–786`. -/
structure _root_.Hilbert16.Blueprint.ControlledPacketTests.WithinWindowControls
    {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι) (K : FamilyControls m) : Prop where
  hard : A.WithinHard K
  explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep)
  floor : FloorAfterStarts A
  buffers : ∀ i, (A.test i).geometry.bufferPower ≤ 8
  jets : ∃ T : OrdinaryTaylorControl A R.taylorOrder, T.constant ≤ K.jets ∧
    ∀ L u, (T.smallJets L).value u ≤ (K.smallJets L).value u

/-- An angular family with its Taylor control lies within uniform controls. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.exists_windowControls
    {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (angular : A.InAngularRooms)
    (explicit : ∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - R.backstep))
    (floor : FloorAfterStarts A) (buffers : ∀ i, (A.test i).geometry.bufferPower ≤ 8)
    (taylor : Nonempty (OrdinaryTaylorControl A R.taylorOrder)) : ∃ c : FamilyControls m, A.WithinWindowControls c := by
  obtain ⟨c, hard⟩ := Hilbert16.Blueprint.ControlledPacketTests.exists_hard angular
  obtain ⟨T⟩ := taylor
  let c' : FamilyControls m := { c with
    smallJets := fun L => addModulus (c.smallJets L) (T.smallJets L)
    jets := T.constant }
  have hard' : A.WithinHard c' :=
    { hard with
      smallJets := fun L u => (hard.smallJets L u).trans (le_add_of_nonneg_right ((T.smallJets L).nonnegative u)) }
  exact ⟨c', hard', explicit, floor, buffers,
    ⟨T, le_rfl, fun L u => le_add_of_nonneg_left ((c.smallJets L).nonnegative u)⟩⟩

end Hilbert16.CleanRoom
