import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.BoundaryCapacity
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.BoundaryLists
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CompletedRoom
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.GeneratorRoom
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PassiveCapacity
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveEnumeration
import Hilbert16.CleanRoom.PassiveInjection
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SingleProfile
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.CompletedChargeComposition
import Hilbert16.CleanRoom.Tools.ControlledAllOrders
/-! # Prefix layouts from the actual bounded readings of added rows -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E}

/-- The layout construction needs actual positive readings of the
recorded bounded additions. The retained physical inputs themselves
need not be stored on the initial stretch. -/
theorem Segment.capacity.layout_with_reads (cap : C.capacity)
    (read : ∀ j : Fin I.n, Fin.castAdd I.k j ∉ range C.retention.position →
      C.boundedOutput (Fin.castAdd I.k j)) :
    let extra := E.n + I.k - (X.n + X.k)
    let le := Nat.sub_le_iff_le_add'.mpr cap.2
    ∃ (L : Layout C extra (Shape.recordInputs C.retention.position C.shape le).card),
      L.records = Shape.records C.retention.position C.shape le ∧
      L.exogenous = Shape.exogenous C.retention.position C.shape le := by
  intro extra le
  have size : X.n + extra + X.k = E.n + I.k := by
    have := cap.1
    unfold extra
    omega
  have old (j : Fin X.k) : Fin.natAdd I.n (C.retention.free j) ∈ range C.retention.position :=
    ⟨Fin.natAdd X.n j, by simp only [Retention.position, Fin.addCases_right]⟩
  obtain ⟨π, fixed, passive⟩ := Shape.passive_permutation C.retention.position
    C.retention.free.toEmbedding old C.shape_fits size le
  let L : Layout C extra (Shape.recordInputs C.retention.position C.shape le).card := {
    perm := π.trans (finCongr (congrArg (E.n + ·) C.sameFree))
    old := fun j => by
      rw [Equiv.trans_apply,fixed]
      exact Fin.ext rfl
    records := Shape.records C.retention.position C.shape le
    exogenous := Shape.exogenous C.retention.position C.shape le
    added := Shape.partition _ _ _
    disjoint := Shape.disjoint_positions _ _ _
    passive := fun i => by
      rw [Equiv.trans_apply,finCongr_apply,InputPlace.ofIndex_cast C.sameFree]
      exact passive i
    free_records := fun i j eq x _ => by rw [eq]; exact C.read_added_free x j
    bounded_records := fun i j eq => by
      rw [eq]
      exact read j ((Shape.mem_records _ _ _).mp ⟨i,eq⟩).1 }
  exact ⟨L,rfl,rfl⟩

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The canonical records of the completed zero-exogenous square
can be used on all chronological boundaries. Genuine bounded
readings of the added rows at the boundaries suffice for the
complete conditioning profile. -/
theorem Layout.controlled_of_boundary_reads {r : ℕ} (L : Layout C 0 r)
    (ok : L.Regular)
    (calculus : Packages.FormulaPacketClosure source)
    (ρ : ℕ → ℝ) (pw loss : ℕ) (pwpos : 1 ≤ pw)
    (decay : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (units : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1)
    (charges : C.chargesAtHits ρ)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain)
    (jac : L.JacobianBound id L.anchor (C.hitScale ρ) loss)
    (read : ∀ j ≤ C.changes.length, ∀ i : Fin I.n,
      Fin.castAdd I.k i ∉ range C.retention.position →
        (C.atBoundary j).boundedOutput (Fin.castAdd I.k i)) :
    ∃ (r' : ℕ) (M : Layout C 0 r'), M.Regular ∧
      ∀ order : ℕ, ∃ D : PrefixData I, M.Controlled D ρ order none := by
  let le : 0 ≤ (Shape.passiveInputs C.retention.position C.shape).card := Nat.zero_le _
  let r' := (Shape.recordInputs C.retention.position C.shape le).card
  let M : Layout C 0 r' :=
    { perm := L.perm
      old := L.old
      records := Shape.records C.retention.position C.shape le
      exogenous := Shape.exogenous C.retention.position C.shape le
      added := Shape.partition _ _ _
      disjoint := Shape.disjoint_positions _ _ _
      passive := fun i => Fin.elim0 i
      free_records := fun i j eq x _ => by rw [eq]; exact C.read_added_free x j
      bounded_records := fun i j eq => by
        have outside := ((Shape.mem_records _ _ _).mp ⟨i,eq⟩).1
        obtain ⟨k,hk⟩ := (L.added _).mpr outside |>.resolve_right (by
          rintro ⟨q,_⟩
          exact Fin.elim0 q)
        rw [eq]
        rw [← hk]
        exact L.bounded_records k j hk }
  have card : r' = r := by
    have a : C.retention.addedCount=r' := by simpa using M.addedCount_eq
    have b : C.retention.addedCount=r := by simpa using L.addedCount_eq
    exact a.symm.trans b
  have square (a : ℕ) : M.square a=L.square a := rfl
  have anchor (a : ℕ) : M.anchor a=L.anchor a := rfl
  have jacM : M.JacobianBound id M.anchor (C.hitScale ρ) loss := jac
  have reg : M.Regular := by
    refine ⟨ok.1,ok.2.1,ok.2.2.1,?_,ok.2.2.2.2⟩
    exact card.trans ok.2.2.2.1
  refine ⟨_,M,reg,?_⟩
  have dim : E.n+I.k-(X.n+X.k)=0 := by
    have card := Fintype.card_congr L.perm
    simp only [Fintype.card_fin] at card
    have k := C.sameFree
    omega
  have fixed : ∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
      X.anchors.point (C.index a) (Fin.natAdd X.n i) := Eventually.of_forall ok.1.fixed_inputs
  have center := fixed.mono M.assemble_anchor_of_free
  have perms : Shape.positions C.retention.position C.shape =
      (List.ofFn M.records,List.ofFn M.exogenous) := by
    unfold Shape.positions
    rw [Shape.arity C.shape_fits,dim,dif_pos (Nat.zero_le _)]
  intro order
  let out := comparisonPowers order pw loss
  have bounds : M.Bounds (C.hitScale ρ) order out none :=
    jacM.comparison center room decay units order
  let D := C.singleProfile (fun _ => out)
    (fun j => (Shape.positions C.retention.position (C.shape.take j)).1)
    (fun j => (Shape.positions C.retention.position (C.shape.take j)).2)
  have recs : List.ofFn M.records = D.recordOrder D.shape.length := by
    change List.ofFn M.records = (Shape.positions C.retention.position (C.shape.take C.shape.length)).1
    rw [List.take_length,perms]
  have exos : List.ofFn M.exogenous = D.exogenousOrder D.shape.length := by
    change List.ofFn M.exogenous = (Shape.positions C.retention.position (C.shape.take C.shape.length)).2
    rw [List.take_length,perms]
  have generators : C.GeneratorsAt E ρ D := C.singleProfile_generators _ _ _ charges
  have completed (j : ℕ) (hj : j ≤ C.changes.length) : C.Completed j ρ order D := by
    let B := C.atBoundary j
    have cap := M.boundary_capacity ok.2.1 (Segment.positions_of_valid ok.2.2.1) hj
    obtain ⟨N,hn,he⟩ := cap.layout_with_reads (read j hj)
    have positions : (List.ofFn N.records,List.ofFn N.exogenous) =
        Shape.positions C.retention.position (C.shape.take (C.structuralIndex j)) := by
      rw [hn,he]
      have h := (Shape.positions_eq _ _ B.shape_fits (Nat.sub_le_iff_le_add'.mpr cap.2)).symm
      exact h.trans (congrArg (Shape.positions C.retention.position) (C.prefix_shape j))
    apply (C.completed_iff_layout j fixed).mpr
    exact ⟨_,_,N,congrArg Prod.fst positions,congrArg Prod.snd positions,
      C.boundary_forward N fixed units (M.room_at_boundary bounds center units le_rfl j) le_rfl⟩
  have first : C.HitRoom I C.earlier ρ out.availableSource := by
    have read := (completed 0 (Nat.zero_le _)).room
    rw [C.stage_zero,show C.structuralIndex 0=0 by simp [Segment.structuralIndex]] at read
    obtain ⟨_,_,h⟩ := read
    exact h
  have gen := C.generatorRoom_of_hits calculus.2.2.2 decay (units.mono fun _ h => h.1)
    pwpos generators first order
  exact ⟨D,ok.1,PrefixInvariant.of_completed units (C.singleProfile_agrees_of_sites _ _ _ (C.admitted_sites_of_calculus calculus)) ok.2.1 gen generators completed,
    recs,exos,bounds⟩

#print axioms Segment.capacity.layout_with_reads
#print axioms Layout.controlled_of_boundary_reads

end Hilbert16.CleanRoom
