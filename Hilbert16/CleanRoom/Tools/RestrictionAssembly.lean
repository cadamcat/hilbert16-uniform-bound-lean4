import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.NormalizationSizes
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SegmentTail
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Through
import Hilbert16.CleanRoom.Tools.RecursionCases
import Hilbert16.CleanRoom.Tools.RecursionCenter
import Hilbert16.CleanRoom.Tools.RecursionInputs
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RestrictionAxis
import Hilbert16.CleanRoom.Tools.RestrictionRetested
/-! # Descent to the exact zero section and lower assertion -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}

/-- The regular derivative is made an independent coordinate along
its selected zeros, and its exact zero section is taken. -/
def SectionDescent (source : RootCertificate P A) : Prop :=
  Packages.FormulaPacketClosure source →
  ∀ (Y : Endpoint source) (z : Fin Y.n) (r parent : ℕ),
    1 < r → Y.NormalizedDirection parent z r → z.val + 1 = Y.n →
    (∃ᶠ a in atTop, derivativeValues Y z r a = 0) →
    Reached source fun Z => ∃ C : Segment Y Y Z,
      C.Plain ∧ C.Hits ∧ (∀ c ∈ C.changes, c.Structural) ∧ Z.n < Y.n

/-- The selected lower calculation may begin on a retested enlarged
chart. Replay the restriction prefix on that insertion. -/
def RestrictionReplay (source : RootCertificate P A) : Prop :=
  Packages.FormulaPacketClosure source → Retests source →
  ∀ {X Y J E : Endpoint source} (B : Segment X X Y) (S : Segment Y J E),
    B.Plain → ∀ hb : B.Hits, (∀ c ∈ B.changes, c.Structural) → 0 < B.shape.length →
    S.Hits → S.retention.LiteralStart S.clock → (∀ j c, S.changes[j]? = some c → S.validChange j c) →
    Reached source fun I => ∃ V : Segment X I J,
      0 < V.shape.length ∧ (∀ j c, V.changes[j]? = some c → V.validChange j c) ∧
      (∀ j ∉ range S.retention.position, ∃ l ∉ range V.retention.position,
        Change.preserves V.changes (InputPlace.ofIndex l) (InputPlace.ofIndex j)) ∧
      (∀ x ∈ E.field.core.realDomain, V.input (S.atStart x) = B.input (S.input x)) ∧
      (V.extend S.suffix).index = B.index ∘ S.index ∧
      (∀ i, (V.extend S.suffix).oldNode i = S.oldNode (B.oldNode i)) ∧
      (∀ i, (V.extend S.suffix).oldFree i = S.oldFree (B.oldFree i)) ∧
      (∀ i, (V.retention.slot i).val = (S.retention.slot (B.outputSlot i hb.slots)).val) ∧
      V.retention.LiteralStart V.clock

theorem restriction_from_descent (origin : RootCertificate P A)
    (sectionDescent : SectionDescent origin.prepared)
    (replay : RestrictionReplay origin.prepared) : Restriction origin := by
  intro given X i r mode high run restrict low
  obtain ⟨rfl, axisReached⟩ := restrict
  change ExactOutput X i
  obtain ⟨Tag, m, k, n, d, F, b, slots, anchors, H, z, direction, zeros⟩ := axisReached
  let Y := H.endpoint
  obtain ⟨B, bp, bh, bv, active, structuralB⟩ := axis_segment direction
  obtain ⟨_, dim, norm, last, _⟩ := direction
  obtain ⟨Tag', m', k', n', d', F', b', slots', anchors', H', D, dp, dh, structuralD, smaller⟩ :=
    sectionDescent given.1 Y z r i.val high norm last zeros
  let Z := H'.endpoint
  let C := B.extend D
  have cp : C.Plain := bp
  have ch : C.Hits := bh.extend dh dp
  have struct : ∀ c ∈ C.changes, c.Structural := by
    intro c hc
    rcases List.mem_append.mp hc with own | rest
    · exact structuralB c own
    · obtain ⟨c', mem, rfl⟩ := List.mem_map.mp rest
      exact (structuralD c' mem).cast _ _
  have act : 0 < C.shape.length := by
    change 0 < ((B.changes ++ D.changes.map
      (Change.cast B.sameFlag.symm B.sameFree.symm)).filterMap Change.shape).length
    rw [List.filterMap_append, List.length_append]
    exact Nat.add_pos_left active _
  have less : Z.n < X.n := smaller.trans_eq dim
  let j := C.outputSlot i ch.slots
  have vanish (a : ℕ) : Z.samples j a = 0 := by
    change (Z.slots j).value (Z.anchors.point a) = 0
    rw [ch.values i _ (Z.anchors.admissible a), ch.exact_hit]
    exact run.1 (C.index a)
  have lowerOutput := (low Z.n less Z rfl j).1 vanish
  obtain ⟨Tag₁,m₁,k₁,n₁,d₁,F₁,b₁,Y₁,A₁,H₁,
    Tag₂,m₂,k₂,n₂,d₂,F₂,b₂,Y₂,A₂,H₂,S,sh,sv,dim',zero,through,literal⟩ := lowerOutput
  obtain ⟨Tag₃,m₃,k₃,n₃,d₃,F₃,b₃,Y₃,A₃,H₃,V,active',valid',added,map,clock,nodes,free,scalar,start⟩ :=
    replay given.1 given.2.1 C S cp ch struct act sh literal sv
  exact Segment.exact_prepend_retested C V S ch sh cp active' valid' sv added map clock
    nodes free scalar start less.le dim' i zero through

#print axioms restriction_from_descent

end Hilbert16.CleanRoom.InductionCases
