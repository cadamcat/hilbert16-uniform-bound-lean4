import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
/-! # The retained initial record and exogenous references

The active prefix retains the original independent inputs through
the given realization. The designated record list is precisely the
old added slots. The remaining independent added inputs are thus
exactly the newly inserted exogenous positions.
Source: `05-elimination.tex:84–98,636–649,870–877,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X I V J E : Endpoint source} {B : Segment X I V} {C : Segment X J E}
  {p : Retention I J} {s : ℕ → ℕ} {plan : List (PendingStep I.m I.k)} {w : StageWidth J}
  {L : Layout C e r} {refs : Fin r ↪ Fin (I.n+I.k)}

/-- The kept ordinary and free embeddings identify the complete
position embedding of the retained physical chart. -/
theorem KeepsActive.position (h : KeepsActive B plan p s w C) :
    ∀ i, C.retention.position i = p.position (B.retention.position i) := by
  intro i
  induction i using Fin.addCases with
  | left i =>
    change C.retention.position (Fin.castAdd X.k i) = _
    rw [Retention.position,Fin.addCases_left,h.2.2.2.1]
    change Fin.castAdd J.k (p.ordinary (B.retention.ordinary i)) = p.position (B.retention.position (Fin.castAdd X.k i))
    simp only [Retention.position,Fin.addCases_left]
  | right i =>
    change C.retention.position (Fin.natAdd X.n i) = _
    rw [Retention.position,Fin.addCases_right,h.2.2.1]
    change Fin.natAdd J.n (p.free (B.retention.free i)) = p.position (B.retention.position (Fin.natAdd X.n i))
    simp only [Retention.position,Fin.addCases_right]

/-- Once the old added records occupy their prescribed positions,
no further choice of the exogenous reference set is possible. -/
theorem KeepsActive.exogenous_range (h : KeepsActive B plan p s w C)
    (references : References B refs) (records : ∀ i, L.records i=p.position (refs i)) :
    ∀ j, j ∈ range L.exogenous ↔ j ∉ range p.position := by
  intro j
  constructor
  · intro hx inside
    obtain ⟨q,rfl⟩ := inside
    have newOutside : p.position q ∉ range C.retention.position := (L.added _).mp (.inr hx)
    have oldOutside : q ∉ range B.retention.position := by
      rintro ⟨i,rfl⟩
      exact newOutside ⟨i,h.position i⟩
    obtain ⟨i,hi⟩ := (references q).mpr oldOutside
    have record : p.position q ∈ range L.records := ⟨i,(records i).trans (congrArg p.position hi)⟩
    exact Set.disjoint_left.mp L.disjoint record hx
  · intro hx
    have outside : j ∉ range C.retention.position := by
      rintro ⟨i,rfl⟩
      exact hx ⟨B.retention.position i,(h.position i).symm⟩
    rcases (L.added j).mpr outside with ⟨i,rfl⟩ | he
    · exact False.elim (hx ⟨refs i,(records i).symm⟩)
    · exact he

namespace Segment

variable {K : Endpoint source} (G : Segment X J K)

/-- Added positions which are retained through the completed block
are exact scalar readings at the later chart. -/
theorem added_trace_at_regular_prefix (dim : J.n=K.n)
    (keep : ∀ i ∉ range G.retention.position, ∀ sh ∈ G.shape, sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    {i : Fin (J.n+J.k)} {j : Fin (K.n+K.k)} (outside : i ∉ range G.retention.position)
    (same : Fin.cast (congrArg₂ Nat.add dim G.sameFree) i=j) :
    Change.preserves G.changes (InputPlace.ofIndex i) (InputPlace.ofIndex j) := by
  rw [← same,InputPlace.ofIndex_cast G.sameFree]
  exact Change.preserves_of_each _ _ (keep i outside)

end Segment

#print axioms KeepsActive.position
#print axioms KeepsActive.exogenous_range
#print axioms Segment.added_trace_at_regular_prefix

end Hilbert16.CleanRoom
