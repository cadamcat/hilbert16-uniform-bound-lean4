import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.BackgroundClosure
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ControlledFromBoundaries
import Hilbert16.CleanRoom.Tools.RestrictionAddedTrace
import Hilbert16.CleanRoom.Tools.SingleRecordLayout
import Hilbert16.CleanRoom.Tools.StructuralArity
import Hilbert16.Retest.PrefixSupport
/-! # The uniform prefix profile of a member with no records

Every added independent position is retained through the completed
changes. Each positive structural boundary therefore has the same
all-exogenous layout. The common terminal inverse estimate, room and
actual monomial charges pay all forward profiles.
Source: `05-elimination.tex:403–435,495–526,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {X J E : Endpoint source} (C : Segment X J E)

private theorem index_place_cast {n k n' k' : ℕ} (hn : n = n') (hk : k = k') (i : Fin (n+k)) :
    InputPlace.ofIndex (Fin.cast (congrArg₂ (·+·) hn hk) i) = InputPlace.ofIndex i := by
  subst n' k'
  rfl

/-- The extra coordinates remain independent at all boundaries
when every completed shape keeps them in their own positions. -/
def all_exogenous_of_kept (dim : J.n = E.n)
    (keep : ∀ i ∉ range C.retention.position, ∀ sh ∈ C.shape,
      sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i)) : Layout C C.retention.addedCount 0 :=
  all_exogenous C dim (fun j => by
    rw [index_place_cast dim C.sameFree]
    exact Change.preserves_of_each _ _ (keep _ ((C.retention.mem_extra _).mp ⟨j,rfl⟩)))

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The controlled profile for a fixed all-exogenous member. -/
theorem all_exogenous_profile (calculus : Packages.FormulaPacketClosure source) (dim : J.n = E.n)
    (keep : ∀ i ∉ range C.retention.position, ∀ sh ∈ C.shape,
      sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i))
    (hits : C.Hits) (active : 0 < C.shape.length)
    (noPromotion : ∀ c ∈ C.changes, (match c with | .promotion .. => false | _ => true) = true)
    (valid : ∀ j c, C.changes[j]? = some c → C.validChange j c)
    (ρ : ℕ → ℝ) (pw loss : ℕ)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (units : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (charges : C.chargesAtHits ρ)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point) E.field.core.realDomain)
    (jacobian : (all_exogenous_of_kept C dim keep).JacobianBound id (all_exogenous_of_kept C dim keep).anchor
      (C.hitScale ρ) loss) :
    let L := all_exogenous_of_kept C dim keep
    L.Regular ∧ ∀ order, ∃ D : PrefixData J, L.Controlled D ρ order none := by
  let L := all_exogenous_of_kept C dim keep
  have full := C.noRestriction_of_ordinaryCount dim
  have inverse := jacobian.choose_spec.2.mono fun _ h => h.1
  have regular : L.Regular := by
    refine ⟨hits,full,valid,?_,inverse⟩
    apply Eq.symm
    apply List.length_eq_zero_iff.mpr
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    have no := noPromotion c hc
    cases c <;> simp_all
  let records (_ : ℕ) : List (Fin (J.n+J.k)) := []
  let extra (_ : ℕ) : List (Fin (J.n+J.k)) := List.ofFn C.retention.extra
  refine ⟨regular,fun order => L.controlled_of_boundary_layouts calculus hits (fun X => X.near_background_jets)
    ρ order pw loss lim units full active charges room jacobian records extra ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ ?_⟩
  intro j hj positive
  let Q := C.atBoundary j
  have arity : J.n = (C.stage j).n := (C.boundary_ordinaryCount dim j).symm
  have keepQ : ∀ i ∉ range Q.retention.position, ∀ sh ∈ Q.shape,
      sh.keeps (InputPlace.ofIndex i) (InputPlace.ofIndex i) := by
    intro i hi sh mem
    apply keep i hi sh
    change sh ∈ (C.changes.take j).filterMap Change.shape at mem
    obtain ⟨c,hc,eq⟩ := List.mem_filterMap.mp mem
    exact List.mem_filterMap.mpr ⟨c,List.mem_of_mem_take hc,eq⟩
  exact ⟨Q.retention.addedCount,0,all_exogenous_of_kept Q arity keepQ,rfl,rfl⟩

#print axioms all_exogenous_profile

end Hilbert16.CleanRoom.Layout
