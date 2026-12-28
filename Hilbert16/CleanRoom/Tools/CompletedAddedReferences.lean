import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnchorPath
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CompletedAnchorRecovery
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
/-! # Exact added reference coordinates across the regular block

The regular calculation preserves the entire passive added block
and all independent free inputs. Its exact old hits and absence of
adjustment identify the actual earlier reference anchor.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:636–649`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J K : Endpoint source}

set_option backward.isDefEq.respectTransparency false in
/-- The extra ordinary coordinates and all free coordinates of
the earlier anchor are read at the completed anchor on the same
chronological indices. -/
theorem passive_reference_reads_of_free (C : Segment X J K) (kept : J.AnchorsKept K C.earlier)
    (pass : C.retention.Passive) (free : ∀ j, Change.preserves C.changes (.free j) (.free j))
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) :
    ∀ᶠ a in atTop,
      (∀ (i : Fin J.n) (j : Fin K.n), i.val = j.val → i ∉ range C.retention.ordinary →
        J.field.ordinaryInput (J.anchors.point (J.indexAt K C.earlier a)) i = K.field.ordinaryInput (K.anchors.point a) j) ∧
      (∀ (i : Fin J.k) (j : Fin K.k), i.val = j.val →
        J.field.freeInput (J.anchors.point (J.indexAt K C.earlier a)) i = K.field.freeInput (K.anchors.point a) j) := by
  filter_upwards [kept] with a fixed
  constructor
  · intro i j eq fresh
    have bound := (pass.ordinary_not_range i).mp fresh
    have trace : Change.preserves C.changes (InputPlace.ofIndex (Fin.castAdd J.k i)) (InputPlace.ofIndex (Fin.castAdd K.k j)) := by
      rw [InputPlace.ofIndex_left,InputPlace.ofIndex_left,← eq]
      exact Change.preserves_of_each _ _ (keep i.val bound)
    have read := C.read_retained trace (K.anchors.point a)
    change C.atStart (K.anchors.point a) (Fin.castAdd J.k i) = K.anchors.point a (Fin.castAdd K.k j) at read
    change J.anchors.point (J.indexAt K C.earlier a) (Fin.castAdd J.k i) = K.anchors.point a (Fin.castAdd K.k j)
    rw [← fixed]
    exact read
  · intro i j eq
    have trace : Change.preserves C.changes (InputPlace.ofIndex (Fin.natAdd J.n i)) (InputPlace.ofIndex (Fin.natAdd K.n j)) := by
      rw [InputPlace.ofIndex_right,InputPlace.ofIndex_right,← eq]
      exact free i.val
    have read := C.read_retained trace (K.anchors.point a)
    change C.atStart (K.anchors.point a) (Fin.natAdd J.n i) = K.anchors.point a (Fin.natAdd K.n j) at read
    change J.anchors.point (J.indexAt K C.earlier a) (Fin.natAdd J.n i) = K.anchors.point a (Fin.natAdd K.n j)
    rw [← fixed]
    exact read

theorem passive_reference_reads (C : Segment X J K) (kept : J.AnchorsKept K C.earlier)
    (pass : C.retention.Passive) (structural : ∀ c ∈ C.changes, c.Structural)
    (keep : ∀ a < J.n-X.n, ∀ sh ∈ C.shape, sh.keeps (.ordinary a) (.ordinary a)) :
    ∀ᶠ a in atTop,
      (∀ (i : Fin J.n) (j : Fin K.n), i.val = j.val → i ∉ range C.retention.ordinary →
        J.field.ordinaryInput (J.anchors.point (J.indexAt K C.earlier a)) i = K.field.ordinaryInput (K.anchors.point a) j) ∧
      (∀ (i : Fin J.k) (j : Fin K.k), i.val = j.val →
        J.field.freeInput (J.anchors.point (J.indexAt K C.earlier a)) i = K.field.freeInput (K.anchors.point a) j) :=
  passive_reference_reads_of_free C kept pass (Change.structural_preserves_free _ structural) keep

#print axioms passive_reference_reads

end Hilbert16.CleanRoom.Segment
