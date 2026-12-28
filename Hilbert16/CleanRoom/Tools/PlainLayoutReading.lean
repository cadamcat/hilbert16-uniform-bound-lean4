import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.Tools.BoundedSquareComposition
import Hilbert16.CleanRoom.Tools.PlainTerminalProfile
/-! # The assembled ordinary coordinates of an unchanged start -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X E : Endpoint source}
  (C : Segment X X E) (plain : C.Plain) (dim : E.n=X.n)

theorem plain_layout_ordinary (j : Fin E.n) :
    (C.plain_layout plain dim).perm (Fin.castAdd X.k (Fin.cast dim j)) = Fin.castAdd E.k j := by
  simp [Segment.plain_layout]

theorem plain_layout_assemble (hits : C.Hits) (a : ℕ) (x : Space X.n) :
    (C.plain_layout plain dim).assemble a x =
      Fin.append (fun j => x (Fin.cast dim j)) (E.field.freeInput (E.anchors.point a)) := by
  let L := C.plain_layout plain dim
  funext i
  induction i using Fin.addCases with
  | left j =>
    rw [← C.plain_layout_ordinary plain dim j,Layout.assemble,Equiv.symm_apply_apply]
    rw [C.plain_layout_ordinary plain dim j,Fin.append_left,Fin.append_left]
  | right j =>
    obtain ⟨l,rfl⟩ : ∃ l, C.oldFree l=j := by
      rw [show C.oldFree = Fin.cast C.sameFree by funext l; exact plain.oldFree l]
      exact (finCongr C.sameFree).surjective j
    rw [L.assemble_free a x (L.anchor a),L.assemble_anchor hits,Fin.append_right]
    rfl

theorem plain_layout_square (a : ℕ) (x : Space X.n) :
    (C.plain_layout plain dim).square a x =
      X.field.ordinaryInput (C.input ((C.plain_layout plain dim).assemble a x)) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    simp only [Layout.square,Layout.physical,Fin.append_left]
    rfl
  | right j => exact Fin.elim0 j

#print axioms plain_layout_ordinary
#print axioms plain_layout_assemble
#print axioms plain_layout_square

end Hilbert16.CleanRoom.Segment
