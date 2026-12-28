import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.RoomAcrossPromotion
/-! # The bounds of a layout from its room across the added free scales

The room of a layout across the free inputs outside a chosen family contains
the power balls of the final chart on the slice of that family, hence on the
slice of all old free inputs. With an inverse Jacobian bound at the anchor this
gives the bounds of the layout without accuracy, at the comparison powers of
the room power and the loss.
Source: `05-elimination.tex:84–98,184–200,383–400,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r pw loss : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {L : Layout C e r} {ρ : ℕ → ℝ}

/-- The room across the free inputs outside a family contains the power balls
of the final chart on the slice of the family. -/
theorem roomIn_of_roomAcross (h : C.Hits) {kF : ℕ} {fr : Fin kF → Fin X.k} {π : ℕ}
    (room : L.RoomAcross fr ρ π) :
    RoomIn E.anchors.point ρ π (frozenSlice (fun j => C.oldFree (fr j)) E.anchors.point)
      E.field.core.realDomain := by
  obtain ⟨c, hc, ev⟩ := L.room_of_roomAcross h room
  exact ⟨c, hc, ev.mono fun a ha y hy => ha y hy.2 (mem_ball.mp hy.1)⟩

/-- The room across the free inputs outside a family contains the power balls
of the final chart on the slice of all old free inputs. -/
theorem terminal_room_of_roomAcross (h : C.Hits) {kF : ℕ} {fr : Fin kF → Fin X.k} {π : ℕ}
    (room : L.RoomAcross fr ρ π) :
    RoomIn E.anchors.point ρ π (frozenSlice C.oldFree E.anchors.point) E.field.core.realDomain :=
  (roomIn_of_roomAcross h room).slice_mono fun i => frozenSlice_subset_comp C.oldFree fr _ i

/-- The bounds without accuracy from the room across the added free scales
and an inverse Jacobian bound at the anchor. -/
theorem bounds_of_roomAcross (h : C.Hits) {kF : ℕ} {fr : Fin kF → Fin X.k}
    (room : L.RoomAcross fr ρ pw) (inv : L.JacobianBound id L.anchor ρ loss)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (order : ℕ) :
    L.Bounds ρ order (comparisonPowers order pw loss) none :=
  inv.comparison (Eventually.of_forall fun i => L.assemble_anchor h i)
    (terminal_room_of_roomAcross h room) lim unit order

/-- The same with the original free inputs held. -/
theorem bounds_of_roomAcrossAdded (h : C.Hits) (room : L.RoomAcrossAdded ρ pw)
    (inv : L.JacobianBound id L.anchor ρ loss)
    (lim : Tendsto ρ atTop (𝓝 0)) (unit : ∀ᶠ i in atTop, 0 < ρ i ∧ ρ i ≤ 1) (order : ℕ) :
    L.Bounds ρ order (comparisonPowers order pw loss) none :=
  bounds_of_roomAcross h room inv lim unit order

#print axioms roomIn_of_roomAcross
#print axioms terminal_room_of_roomAcross
#print axioms bounds_of_roomAcross
#print axioms bounds_of_roomAcrossAdded

end Hilbert16.CleanRoom.Layout
