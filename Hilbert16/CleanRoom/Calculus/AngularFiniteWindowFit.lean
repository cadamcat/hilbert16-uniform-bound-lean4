import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowFrame
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawLocalWindowLift
import Hilbert16.RequestRooms.AngularRooms
/-! # Fitting the window services of a finite calculation

The ordinary neighbourhood and the angle cap are selected for the
largest of the finitely many working orders, with the background jets
of the chart on the same neighbourhood.
Source: 03-separation.tex:91–112,142–147,191–205;
04-calculus.tex:34–77,199–241,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {mark : (ℂ → ComplexSpace k) → Bool → Fin m → Tag}
  {near near' : Set (ComplexSpace n)} {depth : RayDepth C} {order jets : ℕ} {power side lead : ℝ}
  {W : PacketRequest m n k b}

theorem WindowServesRoomsAt.monoRoom
    (serve : WindowServesRoomsAt C mark order power near depth jets W side lead) (small : near' ⊆ near) :
    WindowServesRoomsAt C mark order power near' depth jets W side lead := by
  intro n₀ b₀ R ι A sides angles jet taylor rooms explicit inner low high localNear X box room before
  exact serve A sides angles jet taylor rooms explicit inner low high X (box.trans small) room before

theorem WindowServesRoomsWith.monoRoom
    (serve : WindowServesRoomsWith C mark order power near depth jets W) (small : near' ⊆ near) :
    WindowServesRoomsWith C mark order power near' depth jets W := by
  obtain ⟨lead, lead0, atClass⟩ := serve
  refine ⟨lead, lead0, fun Q same cap => ?_⟩
  obtain ⟨side, read⟩ := atClass Q same cap
  exact ⟨side, read.monoRoom small⟩

/-- All admissions of a finite calculation use the service below the
ceiling of their largest working order. -/
theorem exists_windowFit_of_finiteAdmissions {σ : Type} [Fintype σ]
    (request : σ → PacketRequest m n k b)
    (backgrounds : ∃ U : Set (ComplexSpace n), RealNeighbourhood C U ∧ WindowBackgroundsIn C U order)
    (windows : ∀ bound : ℕ, ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood C U ∧ (∀ j, 0 < ceiling j) ∧
      ∀ Q : PacketRequest m n k b, Q.jetOrder ≤ bound → Q.taylorOrder ≤ bound →
        (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith C mark order power U depth jets Q) :
    ∃ (U : Set (ComplexSpace n)) (ceiling : Fin m → ℝ) (jets : ℕ),
      RealNeighbourhood C U ∧ (∀ j, 0 < ceiling j) ∧ WindowBackgroundsIn C U order ∧
      ∀ i (Q : PacketRequest m n k b), Q.jetOrder = (request i).jetOrder →
        Q.taylorOrder = (request i).taylorOrder → (∀ j, Q.maximumJoinEpsilon j ≤ ceiling j) →
        WindowServesRoomsWith C mark order power U depth jets Q := by
  classical
  let bound := Finset.univ.sup fun i => max (request i).jetOrder (request i).taylorOrder
  obtain ⟨B, inB, jetsB⟩ := backgrounds
  obtain ⟨U, ceiling, jets, inU, positive, serve⟩ := windows bound
  refine ⟨B ∩ U, ceiling, jets, ⟨inB.opened.inter inU.opened, ⟨inB.contains, inU.contains⟩,
    fun x hx => inB.real x hx.1⟩, positive, jetsB.on_subset inter_subset_left, ?_⟩
  intro i Q jet taylor angles
  have large : max (request i).jetOrder (request i).taylorOrder ≤ bound :=
    Finset.le_sup (f := fun i => max (request i).jetOrder (request i).taylorOrder) (Finset.mem_univ _)
  exact (serve Q (jet.trans_le ((le_max_left _ _).trans large))
    (taylor.trans_le ((le_max_right _ _).trans large)) angles).monoRoom inter_subset_right

#print axioms WindowServesRoomsWith.monoRoom
#print axioms exists_windowFit_of_finiteAdmissions

end Hilbert16.CleanRoom.JointGrowth
