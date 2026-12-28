import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.ControlledFromBoundaries
/-! # The common profile from fixed structural data

Keep the selected structural list, equation and argument germs,
monomial generators and record orders. A uniform choice of the source
and inverse powers at structural boundaries suffices for the actual
chronological prefix tests of every member of that family.
Source: `05-elimination.tex:403–435,495–526,649–673,943–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {ρ : ℕ → ℝ} {order : ℕ} {accuracy : Option ℕ}

/-- Only the initial identity layout uses a different power entry. -/
def PrefixData.withBoundaryPowers (D : PrefixData I) (p : Powers) : PrefixData I :=
  {D with powers := fun j => if j = 0 then Powers.start (p.availableSource+1) else p}

namespace Layout

/-- The measured terminal inverse and the actual boundary layouts
verify the common profile using the already selected chronological data.
No choice made here depends upon the requested record accuracy. -/
theorem controlled_of_fixed_boundary_data (L : Layout C e r) (D : PrefixData I) (p : Powers)
    (hits : C.Hits) (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (full : C.noRestriction) (nonempty : 0 < C.shape.length)
    (agreement : D.agrees C) (generators : C.GeneratorsAt E ρ D)
    (initial : D.recordOrder 0 = [] ∧ D.exogenousOrder 0 = List.ofFn C.retention.extra)
    (last : List.ofFn L.records = D.recordOrder D.shape.length ∧
      List.ofFn L.exogenous = D.exogenousOrder D.shape.length)
    (boundaries : ∀ j, j < C.changes.length → 0 < C.structuralIndex j →
      ∃ (e' r' : ℕ) (Q : Layout (C.atBoundary j) e' r'),
        List.ofFn Q.records = D.recordOrder (C.structuralIndex j) ∧
          List.ofFn Q.exogenous = D.exogenousOrder (C.structuralIndex j))
    (final : L.Bounds (C.hitScale ρ) order p accuracy) :
    L.Controlled (D.withBoundaryPowers p) ρ order accuracy := by
  let data := D.withBoundaryPowers p
  have fixed : ∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
      X.anchors.point (C.index a) (Fin.natAdd X.n i) := Eventually.of_forall hits.fixed_inputs
  have ends : data.powers data.shape.length = p := by
    change (if D.shape.length = 0 then _ else _) = _
    rw [← agreement.1,if_neg nonempty.ne']
  have start : data.recordOrder 0 = [] ∧ data.exogenousOrder 0 = List.ofFn C.retention.extra ∧
      data.powers 0 = Powers.start (p.availableSource+1) := by
    refine ⟨initial.1,initial.2,?_⟩
    change (if (0 : ℕ) = 0 then Powers.start (p.availableSource+1) else p) = Powers.start (p.availableSource+1)
    simp
  have bounds : L.Bounds (C.hitScale ρ) order (data.powers data.shape.length) accuracy := by
    rwa [ends]
  refine ⟨hits,?_,last.1,last.2,bounds⟩
  refine L.prefix_of_active jets lim unit agreement full fixed generators (Nat.succ_pos _) start
    ?_ last.1 last.2 bounds ?_
  · rw [ends]
    exact Nat.le_succ _
  · intro j hj positive
    obtain ⟨e',r',Q,recs,extras⟩ := boundaries j hj positive
    apply (C.completed_iff_layout j fixed).mpr
    have room := L.room_at_boundary final (fixed.mono L.assemble_anchor_of_free) unit le_rfl j
    have entry : data.powers (C.structuralIndex j) = p := if_neg positive.ne'
    refine ⟨e',r',Q,recs,extras,?_⟩
    rw [entry]
    exact C.boundary_forward Q fixed unit room le_rfl

#print axioms controlled_of_fixed_boundary_data

end Layout
end Hilbert16.CleanRoom
