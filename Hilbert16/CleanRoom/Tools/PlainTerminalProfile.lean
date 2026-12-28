import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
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
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSegment
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.PrefixFromHits
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SingleProfile
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.BoundedPlainVisibleComposition
import Hilbert16.CleanRoom.Tools.CompletedChargeComposition
import Hilbert16.Retest.PrefixSupport
/-! # The completed prefix layouts on an unchanged initial chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X E : Endpoint source}
  {C : Segment X X E}

/-- Every completed boundary with no restriction or promotion has
the same ordinary dimension as its initial chart. -/
theorem Segment.dimension_without_consumption (C : Segment X X E)
    (full : C.noRestriction) (none : C.promotionCount=0) :
    E.n=X.n := by
  have preserve (cs : List (Shape X.m X.k)) (a b : ℕ)
      (fit : Follows Shape.fits cs a b)
      (noRes : ∀ l, Shape.restrict l ∉ cs)
      (noProm : (cs.map Shape.promotes).sum=0) : b=a := by
    induction cs generalizing a b with
    | nil => exact fit.symm
    | cons c cs ih =>
      obtain ⟨mid,head,tail⟩ := fit
      have left : c.promotes=0 := by
        simp only [List.map_cons,List.sum_cons] at noProm
        omega
      have right : (cs.map Shape.promotes).sum=0 := by
        simp only [List.map_cons,List.sum_cons] at noProm
        omega
      have eq : mid=a := by
        cases c
        all_goals try exact head.2.trans head.1.symm
        case promotion => simp [Shape.promotes] at left
        case restrict l => exact False.elim (noRes l (by simp))
      exact (ih mid b tail (fun l h => noRes l (List.mem_cons_of_mem _ h)) right).trans eq
  apply preserve C.shape X.n E.n C.shape_fits
  · intro l mem
    obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp mem
    cases c <;> simp [Change.shape] at eq
    subst l
    exact full _ hc
  · rwa [C.promotion_sum]

/-- At each boundary on an unchanged start, all independent inputs
remain physical. There are no added rows requiring stored recodings. -/
def Segment.plain_layout (C : Segment X X E) (plain : C.Plain) (dim : E.n=X.n) :
    Layout C 0 0 := by
  let σ : Fin (X.n+0) ≃ Fin E.n := finCongr dim.symm
  let τ : Fin X.k ≃ Fin E.k := finCongr C.sameFree
  let π := finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)
  refine { perm := π
           old := ?_
           records := ⟨Fin.elim0,fun j => Fin.elim0 j⟩
           exogenous := ⟨Fin.elim0,fun j => Fin.elim0 j⟩
           added := ?_
           disjoint := ?_
           passive := fun j => Fin.elim0 j
           free_records := fun i => Fin.elim0 i
           bounded_records := fun i => Fin.elim0 i }
  · intro j
    rw [plain.oldFree]
    simp [π,τ]
  · intro j
    constructor
    · rintro (⟨a,_⟩ | ⟨a,_⟩) <;> exact Fin.elim0 a
    · intro h
      rw [plain.1] at h
      exact False.elim (h ⟨j,Retention.identity_position X j⟩)
  · exact disjoint_left.mpr fun _ ⟨j,_⟩ _ => Fin.elim0 j

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A terminal room and inverse Jacobian pay the full profile in
every order on a completed unchanged-start calculation. All
intermediate layouts are built directly on their independent
ordinary coordinates. -/
theorem Layout.controlled_of_plain_terminal_room (L : Layout C 0 0) (ok : L.Regular)
    (plain : C.Plain)
    (calculus : Packages.FormulaPacketClosure source)
    (ρ : ℕ → ℝ) (pw loss : ℕ) (pwpos : 1 ≤ pw)
    (decay : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (units : ∀ᶠ a in atTop, 0 < C.hitScale ρ a ∧ C.hitScale ρ a ≤ 1)
    (charges : C.chargesAtHits ρ)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain)
    (jac : L.JacobianBound id L.anchor (C.hitScale ρ) loss) :
    ∀ order : ℕ, ∃ D : PrefixData X, L.Controlled D ρ order none := by
  intro order
  let out := comparisonPowers order pw loss
  have size : out.availableSource=pw := rfl
  have fixed : ∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd X.n (C.retention.free i)) =
      X.anchors.point (C.index a) (Fin.natAdd X.n i) := Eventually.of_forall ok.1.fixed_inputs
  have center := fixed.mono L.assemble_anchor_of_free
  have bounds : L.Bounds (C.hitScale ρ) order out none :=
    jac.comparison center room decay units order
  let D := C.singleProfile (fun _ => out) (fun _ => []) (fun _ => [])
  have generators : C.GeneratorsAt E ρ D := C.singleProfile_generators _ _ _ charges
  have count : C.promotionCount=0 := ok.count.symm
  have completed (j : ℕ) (hj : j ≤ C.changes.length) : C.Completed j ρ order D := by
    let B := C.atBoundary j
    have Bp : B.Plain := plain
    have none : B.noRestriction := fun l hc => ok.2.1 l (List.mem_of_mem_take hc)
    have noProm : B.promotionCount=0 := by
      unfold Segment.promotionCount at count ⊢
      apply List.length_eq_zero_iff.mpr
      refine List.eq_nil_iff_forall_not_mem.mpr fun c mem => ?_
      obtain ⟨mem,yes⟩ := List.mem_filter.mp mem
      have cMem : c ∈ C.changes := List.mem_of_mem_take mem
      have all : c ∈ C.changes.filter (fun c => match c with | .promotion .. => true | _ => false) :=
        List.mem_filter.mpr ⟨cMem,yes⟩
      have empty := List.length_eq_zero_iff.mp count
      have empty' : C.changes.filter (fun c : Change X.m X.k =>
          match c with | .promotion .. => true | _ => false) = [] := by
        convert empty using 1 <;> (apply congrArg (fun f => C.changes.filter f); funext q; cases q <;> rfl)
      rw [empty'] at all
      exact List.not_mem_nil all
    let M := B.plain_layout Bp (B.dimension_without_consumption none noProm)
    apply (C.completed_iff_layout j fixed).mpr
    refine ⟨0,0,M,?_,?_,?_⟩
    · rfl
    · rfl
    · exact C.boundary_forward M fixed units (L.room_at_boundary bounds center units le_rfl j) le_rfl
  have first : C.HitRoom X C.earlier ρ out.availableSource := by
    have r := (completed 0 (Nat.zero_le _)).room
    rw [C.stage_zero,show C.structuralIndex 0=0 by simp [Segment.structuralIndex]] at r
    obtain ⟨_,_,rr⟩ := r
    exact rr
  have gen := C.generatorRoom_of_hits calculus.2.2.2 decay (units.mono fun _ h => h.1)
    (size.symm ▸ pwpos) generators first order
  exact ⟨D,ok.1,PrefixInvariant.of_completed units (C.singleProfile_agrees_of_sites _ _ _ (C.admitted_sites_of_calculus calculus)) ok.2.1 gen generators completed,
    rfl,rfl,bounds⟩

#print axioms Segment.dimension_without_consumption
#print axioms Layout.controlled_of_plain_terminal_room

end Hilbert16.CleanRoom
