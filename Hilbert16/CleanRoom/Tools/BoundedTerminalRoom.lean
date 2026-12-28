import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedAssembly
import Hilbert16.CleanRoom.Tools.BoundedResidualKind
import Hilbert16.CleanRoom.Tools.RecursionOrder
/-! # The terminal source room of the lower bounded-order calculation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X : Endpoint source} {i : Fin (X.d+1)} {p : ℕ} {mode : Mode}

/-- The free inputs of the completed calibrated prefix are precisely
its original free inputs. -/
theorem BoundedPrefix.oldFree_surjective (B : BoundedPrefix X i p mode) :
    Function.Surjective B.segment.oldFree := by
  intro a
  obtain ⟨j,h⟩ := B.free_surjective (Fin.cast B.segment.sameFree.symm a)
  exact ⟨j,by simp only [Segment.oldFree,h,Fin.cast_cast,Fin.cast_eq_self]⟩

variable (B : BoundedPrefix X i p mode) {J I' D : Endpoint source}
  (S : Segment B.E J D) (C : Segment X I' D)

/-- Both controls are read at the same original physical hit, even
when the lower calculation retests the calibrated endpoint. -/
theorem BoundedPrefix.terminal_width_eq
    (clock : C.index = B.segment.index ∘ S.index) :
    S.hitScale (fun a => min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.clock a)|) =
      C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) := by
  funext a
  change min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.index a)| =
    min 1 |X.samples i (C.index a)|
  rw [clock,Segment.samples_hit B.segment B.regular.1 i]
  rfl

/-- The old-free slice of the composed hit equals the old-free slice
of the lower layout, since the bounded prefix has retained every
free input on its completed chart. -/
theorem BoundedPrefix.terminal_slice_eq
    (free : ∀ j, C.oldFree j = S.oldFree (B.segment.oldFree j)) :
    frozenSlice C.oldFree D.anchors.point = frozenSlice S.oldFree D.anchors.point := by
  funext a
  ext x
  constructor
  · intro hx j
    obtain ⟨l,rfl⟩ := B.oldFree_surjective j
    change x (Fin.natAdd D.n (S.oldFree (B.segment.oldFree l))) = _
    rw [← free l]
    exact hx l
  · intro hx j
    change x (Fin.natAdd D.n (C.oldFree j)) = _
    rw [free j]
    exact hx (B.segment.oldFree j)

set_option backward.isDefEq.respectTransparency false in
/-- The actual lower visible conditioning supplies a terminal cut
power ball in the original problem's controlling sample, and its
inverse Jacobian bound is measured at that very size. No replacement
of the lower reference or choice of a new source ball is needed. -/
theorem BoundedPrefix.terminal_room_of_lower {r order : ℕ} (L : Layout S 0 r)
    (Q : PrefixData J)
    (controlled : L.Controlled Q
      (fun a => min 1 |B.E.samples (B.segment.outputSlot i B.regular.1.slots) (S.clock a)|) order none)
    (clock : C.index = B.segment.index ∘ S.index)
    (free : ∀ j, C.oldFree j = S.oldFree (B.segment.oldFree j))
    (positive : ∀ᶠ a in atTop,
      0 < C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) a ∧
      C.hitScale (fun a => min 1 |X.samples i (C.clock a)|) a ≤ 1) :
    ∃ pw loss : ℕ,
      RoomIn D.anchors.point (C.hitScale (fun a => min 1 |X.samples i (C.clock a)|)) pw
        (frozenSlice C.oldFree D.anchors.point) D.field.core.realDomain ∧
      L.JacobianBound id L.anchor (C.hitScale (fun a => min 1 |X.samples i (C.clock a)|)) loss := by
  have width := B.terminal_width_eq S C clock
  obtain ⟨hits,_,_,_,bounds⟩ := controlled
  have units := positive
  rw [← width] at units
  have room := L.cut_room bounds (Eventually.of_forall (L.assemble_anchor hits)) units le_rfl
  have slice := B.terminal_slice_eq S C free
  rw [width,← slice] at room
  refine ⟨(Q.powers Q.shape.length).availableSource,(Q.powers Q.shape.length).inverseJacobian,room,?_⟩
  obtain ⟨_,_,_,K,_,_,_,hK,near⟩ := bounds
  rw [← width]
  exact ⟨K,hK,near.mono fun _ h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩⟩

#print axioms BoundedPrefix.oldFree_surjective
#print axioms BoundedPrefix.terminal_width_eq
#print axioms BoundedPrefix.terminal_slice_eq
#print axioms BoundedPrefix.terminal_room_of_lower

end Hilbert16.CleanRoom.InductionCases
