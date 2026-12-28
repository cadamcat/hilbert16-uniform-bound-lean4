import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.SingleLiftJacobians
import Hilbert16.CleanRoom.SingleProfile
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
/-! # A controlled fixed member from its boundary layouts

In a fixed ordinary calculation the actual layouts are available
at every structural boundary, including the intervening stores and
cuts. The room transported from the final layout pays their forward
bounds directly. Source: `05-elimination.tex:403–435,495–526,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source} {C : Segment X I E}

/-- The common powers and actual boundary positions of a fixed
member suffice for its full controlled profile. No record-reading
store is required if the boundary layouts already read their records
from their actual independent inputs. -/
theorem controlled_of_boundary_layouts (L : Layout C e r) (calculus : Packages.FormulaPacketClosure source) (hits : C.Hits)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (ρ : ℕ → ℝ) (order pw loss : ℕ)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (full : C.noRestriction) (nonempty : 0 < C.shape.length)
    (charges : C.chargesAtHits ρ)
    (room : RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain)
    (jacobian : L.JacobianBound id L.anchor (C.hitScale ρ) loss)
    (records extra : ℕ → List (Fin (I.n+I.k)))
    (initial : records 0 = [] ∧ extra 0 = List.ofFn C.retention.extra)
    (last : records C.shape.length = List.ofFn L.records ∧ extra C.shape.length = List.ofFn L.exogenous)
    (boundaries : ∀ j, j < C.changes.length → 0 < C.structuralIndex j →
      ∃ (e' r' : ℕ) (Q : Layout (C.atBoundary j) e' r'),
        List.ofFn Q.records = records (C.structuralIndex j) ∧
          List.ofFn Q.exogenous = extra (C.structuralIndex j)) :
    ∃ D : PrefixData I, L.Controlled D ρ order none := by
  let out := comparisonPowers order pw loss
  let D := C.singleProfile (fun j => if j = 0 then Powers.start (pw+1) else out) records extra
  have fixed : ∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
      X.anchors.point (C.index a) (Fin.natAdd X.n i) := Eventually.of_forall hits.fixed_inputs
  have final : L.Bounds (C.hitScale ρ) order out none :=
    jacobian.comparison (fixed.mono L.assemble_anchor_of_free) room lim unit order
  have endPower : D.powers D.shape.length = out := by
    change (if C.shape.length = 0 then _ else _) = _
    rw [if_neg nonempty.ne']
  have agree : D.agrees C := C.singleProfile_agrees_of_sites _ _ _ (C.admitted_sites_of_calculus calculus)
  have data : D.recordOrder 0 = [] ∧ D.exogenousOrder 0 = List.ofFn C.retention.extra ∧
      D.powers 0 = Powers.start (pw+1) := ⟨initial.1,initial.2,by change (if (0 : ℕ) = 0 then Powers.start (pw+1) else out) = Powers.start (pw+1); simp⟩
  have recs : List.ofFn L.records = D.recordOrder D.shape.length := last.1.symm
  have extras : List.ofFn L.exogenous = D.exogenousOrder D.shape.length := last.2.symm
  have bounds : L.Bounds (C.hitScale ρ) order (D.powers D.shape.length) none := by rwa [endPower]
  refine ⟨D,hits,?_,recs,extras,bounds⟩
  refine L.prefix_of_active jets lim unit agree full fixed (C.singleProfile_generators _ _ _ charges)
    (Nat.succ_pos _) data ?_ recs extras bounds ?_
  · rw [endPower]
    exact Nat.le_succ _
  · intro j hj positive
    obtain ⟨e',r',Q,recs',extras'⟩ := boundaries j hj positive
    apply (C.completed_iff_layout j fixed).mpr
    have room' := L.room_at_boundary final (fixed.mono L.assemble_anchor_of_free) unit le_rfl j
    have entry : D.powers (C.structuralIndex j) = out := by
      change (if C.structuralIndex j = 0 then _ else _) = _
      rw [if_neg positive.ne']
    refine ⟨e',r',Q,recs',extras',?_⟩
    rw [entry]
    exact Segment.boundary_forward Q fixed unit room' le_rfl

#print axioms controlled_of_boundary_layouts

end Hilbert16.CleanRoom.Layout
