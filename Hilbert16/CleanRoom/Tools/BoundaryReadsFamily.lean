import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BoundaryCapacity
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.BoundaryLists
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.BoundaryTransfer
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FamilyJacobians
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.InverseMargin
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PassiveCapacity
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveEnumeration
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplacementAssignment
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundaryReadLayouts
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.UniformPrefixPowers
/-! # The common profile of a family from the bounded readings at its boundaries

The layouts at the boundaries of a member need their bounded records only as
bounded readings of the added ordinary inputs of its start at each boundary. A
stored start is one way to give them; a member whose start adds inputs which are
stored only later, or read from a lower member, gives them boundary by boundary.
So the common profile of a family, fixed before the member from its shape and
its retention, holds with these readings in place of a stored start.
Source: `05-elimination.tex:84–98,403–435,495–526,570–588,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E U : Endpoint source}
  {C : Segment X I E} {B : Segment X I U}

/-- A layout carries to a segment of the same shape and retention whose added
ordinary inputs are bounded readings. -/
theorem Layout.same_shape_reads (L : Layout C e r) (same : B.shape = C.shape) (retain : B.retention = C.retention)
    (read : ∀ j : Fin I.n, Fin.castAdd I.k j ∉ range B.retention.position →
      B.boundedOutput (Fin.castAdd I.k j)) :
    ∃ M : Layout B e r, M.records = L.records ∧ M.exogenous = L.exogenous := by
  have dim : E.n = U.n := by
    have right := B.shape_fits
    rw [same] at right
    exact Shape.fits_unique C.shape_fits right
  have k := C.sameFree.symm.trans B.sameFree
  let M : Layout B e r := {
    perm := L.perm.trans (finCongr (congrArg₂ Nat.add dim k))
    old := fun j => by
      rw [Equiv.trans_apply, L.old]
      apply Fin.ext
      change E.n + (C.retention.free j).val = U.n + (B.retention.free j).val
      rw [retain, dim]
    records := L.records
    exogenous := L.exogenous
    added := fun j => by rw [retain]; exact L.added j
    disjoint := L.disjoint
    passive := fun i => by
      rw [Equiv.trans_apply, finCongr_apply, InputPlace.ofIndex_cast k]
      change Follows Shape.keeps B.shape _ _
      rw [same]
      exact L.passive i
    free_records := fun i j eq x _ => by rw [eq]; exact B.read_added_free x j
    bounded_records := fun i j eq => by
      have outside := (L.added (L.records i)).mp (Or.inl ⟨i, rfl⟩)
      rw [eq, ← retain] at outside
      rw [eq]
      exact read j outside }
  exact ⟨M, rfl, rfl⟩

/-- The capacity of a segment whose added ordinary inputs are bounded readings
gives a layout in the positions of its shape. -/
theorem Segment.capacity.lists_with_reads (cap : C.capacity)
    (read : ∀ j : Fin I.n, Fin.castAdd I.k j ∉ range C.retention.position →
      C.boundedOutput (Fin.castAdd I.k j)) :
    ∃ (e r : ℕ) (M : Layout C e r),
      (List.ofFn M.records, List.ofFn M.exogenous) =
        Shape.positions C.retention.position C.shape := by
  obtain ⟨M, recs, extra⟩ := cap.layout_with_reads read
  refine ⟨_, _, M, ?_⟩
  rw [recs, extra]
  exact (Shape.positions_eq _ _ C.shape_fits _).symm

/-- At a replacement the layout of the prefix comes from its capacity, or, at
the last replacement, from the final layout, given the bounded readings there. -/
theorem Layout.at_replacement_reads (L : Layout C e r) (whole : C.noRestriction) (origins : C.residualPositions)
    (j : ℕ) (lt : j + 1 < C.changes.length)
    (read : ∀ i : Fin I.n, Fin.castAdd I.k i ∉ range C.retention.position →
      (C.atBoundary (j + 1)).boundedOutput (Fin.castAdd I.k i)) :
    ∃ (e' r' : ℕ) (M : Layout (C.atBoundary (j + 1)) e' r'),
      C.structuralIndex (j + 1) = C.shape.length →
        List.ofFn M.records = List.ofFn L.records ∧
        List.ofFn M.exogenous = List.ofFn L.exogenous := by
  by_cases last : C.structuralIndex (j + 1) = C.shape.length
  · have same := C.same_shape_atBoundary (last.trans C.structuralIndex_last.symm)
    have agree : (C.atBoundary (j + 1)).shape = C.shape := by
      rw [same]
      change (C.changes.take C.changes.length).filterMap Change.shape = _
      rw [List.take_length]
      rfl
    obtain ⟨M, p, q⟩ := L.same_shape_reads agree rfl read
    exact ⟨e, r, M, fun _ => by rw [p, q]; exact ⟨rfl, rfl⟩⟩
  have cap := L.boundary_capacity whole origins lt.le
  obtain ⟨M, _⟩ := cap.layout_with_reads read
  exact ⟨_, _, M, fun h => (last h).elim⟩

/-- The common orders of the family at a replacement, from the bounded readings there. -/
theorem Layout.common_replacement_reads (L : Layout C e r) {D : PrefixData I} {p : Retention X I}
    (shape : C.shape = D.shape) (retain : C.retention = p)
    (recs : List.ofFn L.records = D.recordOrder D.shape.length)
    (extra : List.ofFn L.exogenous = D.exogenousOrder D.shape.length)
    (whole : C.noRestriction) (origins : C.residualPositions)
    (j : ℕ) (lt : j + 1 < C.changes.length) (change : C.Replaces j)
    (read : ∀ i : Fin I.n, Fin.castAdd I.k i ∉ range C.retention.position →
      (C.atBoundary (j + 1)).boundedOutput (Fin.castAdd I.k i)) :
    ∃ (e' r' : ℕ) (M : Layout (C.atBoundary (j + 1)) e' r'),
      List.ofFn M.records = (D.ordered p).recordOrder (C.structuralIndex (j + 1)) ∧
      List.ofFn M.exogenous = (D.ordered p).exogenousOrder (C.structuralIndex (j + 1)) := by
  have pos := C.replaces_positive change
  by_cases last : C.structuralIndex (j + 1) = D.shape.length
  · obtain ⟨u, v, M, agree⟩ := L.at_replacement_reads whole origins j lt read
    obtain ⟨same, kept⟩ := agree (last.trans (congrArg List.length shape.symm))
    refine ⟨u, v, M, ?_⟩
    rw [last, (D.ordered_last p).1, (D.ordered_last p).2]
    exact ⟨same.trans recs, kept.trans extra⟩
  obtain ⟨u, v, M, lists⟩ := (L.boundary_capacity whole origins lt.le).lists_with_reads read
  change (_, _) = Shape.positions C.retention.position (C.atBoundary (j + 1)).shape at lists
  rw [retain, C.prefix_shape, shape] at lists
  refine ⟨u, v, M, ?_⟩
  simp only [PrefixData.ordered, PrefixData.orderedAt, pos.ne', last, or_self, ite_false]
  exact ⟨congrArg Prod.fst lists, congrArg Prod.snd lists⟩

namespace Segment

variable {D : PrefixData I} {ρ : ℕ → ℝ} {order pw : ℕ}

/-- A completed prefix carries to a later boundary with the same structural
index whose added ordinary inputs are bounded readings. -/
theorem Completed.transfer_reads {j l : ℕ} (prior : C.Completed j ρ order D)
    (index : C.structuralIndex l = C.structuralIndex j)
    (read : ∀ i : Fin I.n, Fin.castAdd I.k i ∉ range C.retention.position →
      (C.atBoundary l).boundedOutput (Fin.castAdd I.k i))
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (le : pw ≤ (D.powers (C.structuralIndex j)).availableSource)
    (room : C.HitRoom (C.stage l) (C.stage_earlier l) ρ pw) :
    C.Completed l ρ order D := by
  apply (C.completed_iff_layout l fixed).mpr
  rw [index]
  obtain ⟨e, r, P, recs, exo, _⟩ := (C.completed_iff_layout j fixed).mp prior
  obtain ⟨Q, hr, he⟩ := P.same_shape_reads (C.same_shape_atBoundary index) rfl read
  refine ⟨e, r, Q, ?_, ?_, boundary_forward Q fixed unit room le⟩
  · rw [hr]
    exact recs
  · rw [he]
    exact exo

end Segment

namespace Layout

variable {D : PrefixData I}

/-- The prefix invariant from the completed prefixes at the replacements, with
bounded readings at every boundary in place of a stored start. -/
theorem prefix_of_replacements_reads (L : Layout C e r)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    {ρ : ℕ → ℝ} {order pw : ℕ} {accuracy : Option ℕ}
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (agree : D.agrees C) (full : C.noRestriction)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (generators : C.GeneratorsAt E ρ D)
    (power : 1 ≤ pw) (data : D.recordOrder 0 = [] ∧
      D.exogenousOrder 0 = List.ofFn C.retention.extra ∧ D.powers 0 = Powers.start pw)
    (le : (D.powers D.shape.length).availableSource ≤ pw)
    (record : List.ofFn L.records = D.recordOrder D.shape.length)
    (extra : List.ofFn L.exogenous = D.exogenousOrder D.shape.length)
    (bounds : L.Bounds (C.hitScale ρ) order (D.powers D.shape.length) accuracy)
    (read : ∀ j ≤ C.changes.length, ∀ i : Fin I.n, Fin.castAdd I.k i ∉ range C.retention.position →
      (C.atBoundary j).boundedOutput (Fin.castAdd I.k i))
    (radius : ∀ a, 0 < a → a ≤ D.shape.length →
      (D.powers D.shape.length).availableSource ≤ (D.powers a).availableSource)
    (change : ∀ j, j + 1 < C.changes.length → ∀ c, C.changes[j]? = some c →
      c.shape.isSome → C.Completed (j + 1) ρ order D) :
    PrefixInvariant C D ρ order := by
  refine L.prefix_of_active jets lim unit agree full fixed generators power data le record extra bounds ?_
  have center := fixed.mono L.assemble_anchor_of_free
  have room := L.room_at_boundary bounds center unit le_rfl
  intro j
  induction j with
  | zero =>
    intro _ pos
    simp [Segment.structuralIndex] at pos
  | succ j ih =>
    intro lt pos
    have lj : j < C.changes.length := by omega
    have step := List.getElem?_eq_getElem lj
    cases hs : C.changes[j].shape with
    | some a => exact change j lt _ step (by rw [hs]; rfl)
    | none =>
      have index := C.structuralIndex_unchanged step hs
      have positive : 0 < C.structuralIndex j := index ▸ pos
      have maxIndex := (C.boundaries_mono lj.le).2
      rw [C.structuralIndex_last, agree.1] at maxIndex
      have le' := radius _ positive maxIndex
      exact (ih lj positive).transfer_reads index (read (j + 1) lt.le) fixed unit le' (room _)

end Layout

/-- The prefix invariant in common powers, with bounded readings at every
boundary in place of a stored start. -/
theorem Layout.prefix_of_common_powers_reads (D : PrefixData I) (L : Layout C e r)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    {ρ : ℕ → ℝ} {order : ℕ} {p : Powers} {accuracy : Option ℕ}
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (agree : D.agrees C) (full : C.noRestriction) (nonempty : 0 < D.shape.length)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (generators : C.GeneratorsAt E ρ D)
    (data : D.recordOrder 0 = [] ∧ D.exogenousOrder 0 = List.ofFn C.retention.extra)
    (record : List.ofFn L.records = D.recordOrder D.shape.length)
    (extra : List.ofFn L.exogenous = D.exogenousOrder D.shape.length)
    (bounds : L.Bounds (C.hitScale ρ) order p accuracy)
    (read : ∀ j ≤ C.changes.length, ∀ i : Fin I.n, Fin.castAdd I.k i ∉ range C.retention.position →
      (C.atBoundary j).boundedOutput (Fin.castAdd I.k i))
    (change : ∀ j, j + 1 < C.changes.length → C.Replaces j →
      ∃ (e' r' : ℕ) (M : Layout (C.atBoundary (j + 1)) e' r'),
        List.ofFn M.records = D.recordOrder (C.structuralIndex (j + 1)) ∧
        List.ofFn M.exogenous = D.exogenousOrder (C.structuralIndex (j + 1)) ∧
        M.forwardAt ((C.stage (j + 1)).indexAt E (C.stage_earlier (j + 1)))
          (fun a l => C.hitAt (C.stage (j + 1)) (C.stage_earlier (j + 1)) a
            (M.perm (Fin.castAdd X.k l))) (C.hitScale ρ) order p) :
    PrefixInvariant C (D.withPowers p) ρ order := by
  have last := D.withPowers_last p nonempty
  refine L.prefix_of_replacements_reads (accuracy := accuracy) jets lim unit agree full fixed
    generators (Nat.succ_pos p.availableSource) ⟨data.1, data.2, rfl⟩ ?_ record extra ?_ read ?_ ?_
  · rw [last]
    exact Nat.le_succ _
  · rw [last]
    exact bounds
  · intro j pos _
    rw [last, D.withPowers_at p pos]
  · intro j hj c eq active
    have rep : C.Replaces j := ⟨c, eq, active⟩
    obtain ⟨e', r', M, recs, exo, estimate⟩ := change j hj rep
    apply (C.completed_iff_layout _ fixed).mpr
    rw [D.withPowers_at p (C.replaces_positive rep)]
    exact ⟨e', r', M, recs, exo, estimate⟩

namespace Layout

/-- Common numerical profile for a family of layouts, with bounded readings at
every boundary of each member in place of a stored start. -/
theorem family_profile_of_jacobians_reads (D : PrefixData I) (placement : Retention X I)
    (order pw loss : ℕ)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (nonempty : 0 < D.shape.length) :
    ∃ p : Powers, p.availableSource = pw ∧ pw < p.inverseSource ∧
      ∀ {E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r) (ρ : ℕ → ℝ),
      Tendsto (C.hitScale ρ) atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) →
      D.agrees C → C.noRestriction → C.retention = placement →
      (∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i)) →
      C.GeneratorsAt E ρ D →
      (D.recordOrder 0 = [] ∧ D.exogenousOrder 0 = List.ofFn C.retention.extra) →
      List.ofFn L.records = D.recordOrder D.shape.length →
      List.ofFn L.exogenous = D.exogenousOrder D.shape.length →
      (∀ j ≤ C.changes.length, ∀ i : Fin I.n, Fin.castAdd I.k i ∉ range C.retention.position →
        (C.atBoundary j).boundedOutput (Fin.castAdd I.k i)) →
      RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
        E.field.core.realDomain →
      L.JacobianBound id L.anchor (C.hitScale ρ) loss →
      (∀ i c, C.changes[i]? = some c → C.validChange i c) →
      let profile := (D.ordered placement).withPowers p
      PrefixInvariant C profile ρ order ∧
        L.Bounds (C.hitScale ρ) order (profile.powers profile.shape.length) none := by
  let out := comparisonPowers order pw loss
  refine ⟨out, rfl, Powers.shrink_margin _ _, ?_⟩
  intro E C e r L ρ lim unit agree full retain fixed generators data records extra read room inv valid
  have final : L.Bounds (C.hitScale ρ) order out none :=
    inv.comparison (fixed.mono L.assemble_anchor_of_free) room lim unit order
  let A := D.ordered placement
  have initial : A.recordOrder 0 = [] ∧ A.exogenousOrder 0 = List.ofFn C.retention.extra :=
    ⟨(D.ordered_first placement).1.trans data.1, (D.ordered_first placement).2.trans data.2⟩
  have last : List.ofFn L.records = A.recordOrder A.shape.length :=
    records.trans (D.ordered_last placement).1.symm
  have other : List.ofFn L.exogenous = A.exogenousOrder A.shape.length :=
    extra.trans (D.ordered_last placement).2.symm
  refine ⟨?_, ?_⟩
  · apply L.prefix_of_common_powers_reads A jets lim unit agree full nonempty fixed generators
      initial last other final read
    intro j hj change
    obtain ⟨_, _, B, recs, exo⟩ := L.common_replacement_reads agree.1 retain records extra full
      (Segment.positions_of_valid valid) j hj change (read (j + 1) hj.le)
    have sub := L.room_at_boundary final (fixed.mono L.assemble_anchor_of_free) unit le_rfl (j + 1)
    exact ⟨_, _, B, recs, exo, Segment.boundary_forward B fixed unit sub le_rfl⟩
  · change L.Bounds _ _ ((A.withPowers out).powers (A.withPowers out).shape.length) none
    rw [A.withPowers_last out nonempty]
    exact final

end Layout

#print axioms Layout.same_shape_reads
#print axioms Segment.capacity.lists_with_reads
#print axioms Layout.at_replacement_reads
#print axioms Layout.common_replacement_reads
#print axioms Segment.Completed.transfer_reads
#print axioms Layout.prefix_of_replacements_reads
#print axioms Layout.prefix_of_common_powers_reads
#print axioms Layout.family_profile_of_jacobians_reads

end Hilbert16.CleanRoom
