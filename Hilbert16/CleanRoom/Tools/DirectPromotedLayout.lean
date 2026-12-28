import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveExpansion
import Hilbert16.CleanRoom.PassiveHistory
import Hilbert16.CleanRoom.PassiveRead
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.SingleRecordLayout
/-! # The record after a direct one-residual promotion

The residual is consumed as an independent layout position but its
value is retained by the actual ordinary solve. The passive initial
ordinary block was carried through the preceding regular changes.
Source: `05-elimination.tex:84–118,710–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X W J K E : Endpoint source}

/-- The actual instructions of a promotion preserve every ordinary
coordinate preceding the solved last coordinate, including a bounded
residual whose value is now read as a record. -/
theorem promotion_reads_ordinary (S : Segment K K E) (l : ℕ) (d : ℕ)
    (c : Space l) (q : Promotion l K.m K.k) (steps : S.changes = [.promotion d c q none])
    (dimK : K.n = l+1) (dimE : E.n = l) (j : Fin l) (x : Space (E.n+E.k)) :
    S.atStart x (Fin.castAdd K.k (Fin.cast dimK.symm j.castSucc)) =
      x (Fin.castAdd E.k (Fin.cast dimE.symm j)) := by
  let a := InputPlace.ordinary j.val
  have trace : Follows Instruction.keeps (S.changes.flatMap Change.instructions) a a := by
    rw [steps]
    exact ⟨a,rfl,a,rfl,a,⟨j.isLt,rfl⟩,rfl⟩
  obtain ⟨_,_,read⟩ := S.retained_changes
  let iK := Fin.castAdd K.k (Fin.cast dimK.symm j.castSucc)
  let iE := Fin.castAdd E.k (Fin.cast dimE.symm j)
  have i₁ : InputPlace.ofIndex iK = a := by simp [iK,a]
  have i₂ : InputPlace.ofIndex iE = a := by simp [iE,a]
  have actual := (read (InputPlace.ofIndex iK) (InputPlace.ofIndex iE)
    (by rw [i₁,i₂]; exact trace) (InputPlace.valid_index iK)).2 x
  rw [InputPlace.read_index,InputPlace.read_index] at actual
  exact actual

/-- The actual original square has exactly one record and no
exogenous inputs. In particular every added ordinary input is read
from the independent coordinates of the promoted output. -/
theorem direct_promoted_layout (C : Segment X J K) (S : Segment K K E)
    (p : Retention W K) (same : W.n = X.n) (sameFree : W.k = X.k) (positive : 0 < X.n)
    (one : K.n+K.k = W.n+W.k+1) (ins : p.sameInsertion C.retention)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a))
    (l : ℕ) (dimK : K.n = l+1) (d : ℕ) (c : Space l) (q : Promotion l K.m K.k)
    (steps : S.changes = [.promotion d c q none]) (dimE : E.n = l)
    (total : E.n+E.k = X.n+X.k) : Nonempty (Layout (C.extend S) 0 1) := by
  have hK : W.n ≤ K.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
  have hJ : X.n ≤ J.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding C.retention.ordinary
  have equal : J.n = K.n := by
    have diff := ins.2.2.2
    omega
  have card := C.retention.addedCount_card
  have free := C.sameFree
  have added : C.retention.addedCount = 1 := by omega
  let Q := C.extend S
  change Nonempty (Layout Q 0 1)
  apply Layout.single_record Q added total
  intro j outside
  have early : j.val < J.n-X.n := (ins.2.2.1.ordinary_not_range j).mp
    ((Retention.position_ordinary_not_range j).mp outside)
  let r : Fin l := ⟨j.val,by omega⟩
  let jK := Fin.cast dimK.symm r.castSucc
  let jE := Fin.cast dimE.symm r
  have trace : Change.preserves C.changes (InputPlace.ofIndex (Fin.castAdd J.k j))
      (InputPlace.ofIndex (Fin.castAdd K.k jK)) := by
    rw [InputPlace.ofIndex_left,InputPlace.ofIndex_left]
    change Change.preserves C.changes (.ordinary j.val) (.ordinary j.val)
    exact Change.preserves_of_each _ _ (keep _ early)
  apply Q.boundedOutput_coordinate _ jE
  intro x hx
  rw [Segment.extend_atStart,Function.comp_apply,C.read_retained trace]
  exact S.promotion_reads_ordinary l d c q steps dimK dimE r x

#print axioms promotion_reads_ordinary
#print axioms direct_promoted_layout

end Hilbert16.CleanRoom.Segment
