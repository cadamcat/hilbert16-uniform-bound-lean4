import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Consumers
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.NonstructuralStep
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.ScalarReads
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ExtendedPrefixIntervals
import Hilbert16.CleanRoom.Tools.ExtendedSuffixIntervals
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.SelectedOperandTransport
/-! # The retained occurrence and dependency list on the selected product

Every earlier instruction is retained with its own equation position,
input map and producing slot. A final selection of anchors composes its
map and clock with the selected continuation; all argument occurrence
matches and all dependency paths therefore remain valid.
Source: `05-elimination.tex:264–332,474–493,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I Y J D E Z : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} (V : Segment X I E)

namespace Endpoint.Earlier

/-- An earlier position survives with exactly the composed maps. -/
theorem extendPosition_mem (h : E.Earlier Z) {p : Position source (E.n+E.k)} (mem : p ∈ E.path) :
    h.extendPosition p ∈ Z.path := by
  apply List.mem_of_mem_take (i := E.path.length)
  rw [h.path_take_eq]
  exact List.mem_map_of_mem mem

/-- Every stored dependency is retained at the corresponding
earlier positions of the longer calculation. -/
theorem feeds_extendPosition (h : E.Earlier Z) {p q : Position source (E.n+E.k)} (edge : E.feeds p q) :
    Z.feeds (h.extendPosition p) (h.extendPosition q) :=
  ⟨h.extendPosition_mem edge.1,h.extendPosition_mem edge.2.1,edge.2.2.1,edge.2.2.2⟩

theorem usedBy_extendPosition (h : E.Earlier Z) {p q : Position source (E.n+E.k)} (path : E.usedBy p q) :
    Z.usedBy (h.extendPosition p) (h.extendPosition q) := by
  induction path with
  | single edge => exact Relation.TransGen.single (h.feeds_extendPosition edge)
  | tail _ edge ih => exact Relation.TransGen.tail ih (h.feeds_extendPosition edge)

end Endpoint.Earlier

namespace Segment

variable (S : Segment E E Z)

/-- Every earlier occurrence stays in the corresponding structural
interval. The additional final quiet positions do not affect it. -/
theorem interval_prefix_mem {a : ℕ} {p : Position source (E.n+E.k)} (mem : p ∈ V.interval a) :
    S.earlier.extendPosition p ∈ (V.extend S).interval a := by
  rw [V.interval_extend S]
  exact List.mem_append_left _ (List.mem_map_of_mem mem)

/-- Dependency matches are transported along the actual earlier
positions, preserving the structural interval index. -/
theorem retainsUses.extend_empty {p : Position source (D.n+D.k)} {q : Position source (E.n+E.k)}
    (keep : C.retainsUses V p q) (empty : S.shape=[]) :
    C.retainsUses (V.extend S) p (S.earlier.extendPosition q) := by
  intro a ha u hu solve used
  obtain ⟨v,hv,sv,edge⟩ := keep a ha u hu solve used
  rw [V.extend_shape_empty (S := S) empty]
  exact ⟨S.earlier.extendPosition v,V.interval_prefix_mem S hv,sv,S.earlier.usedBy_extendPosition edge⟩

/-- The selected analytic-site positions preserve their order as a
sublist of the actual longer structural interval. -/
theorem occurrences_extend_prefix (a : ℕ) :
    List.Sublist ((V.occurrences a).map (fun p => (S.earlier.extendPosition p.1,p.2))) ((V.extend S).occurrences a) := by
  unfold occurrences
  rw [V.interval_extend S,List.flatMap_append,List.map_flatMap,List.flatMap_map]
  simp only [List.map_map]
  apply List.sublist_append_left

end Segment
end Hilbert16.CleanRoom

#print axioms Hilbert16.CleanRoom.Endpoint.Earlier.usedBy_extendPosition
#print axioms Hilbert16.CleanRoom.Segment.retainsUses.extend_empty
#print axioms Hilbert16.CleanRoom.Segment.occurrences_extend_prefix
