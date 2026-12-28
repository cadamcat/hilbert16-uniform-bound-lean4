import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.BoundaryLists
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialPowers
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.InverseMargin
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplacementAssignment
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.UniformPrefixPowers
/-! # Common numerical profile for a family of selected layouts

Fix the profile, source exponent and terminal inverse Jacobian
loss before the member. Earlier layouts need only their ordered
positions and the ball transported from the last layout.
Source: `05-elimination.tex:403–435,495–526,570–588,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source}

theorem family_profile_of_jacobians (D : PrefixData I) (placement : Retention X I)
    (order pw loss : ℕ)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (nonempty : 0 < D.shape.length) :
    ∃ p : Powers, p.availableSource = pw ∧ pw < p.inverseSource ∧
      ∀ {E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
        (ρ : ℕ → ℝ) (s : ℕ),
      Tendsto (C.hitScale ρ) atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) →
      D.agrees C → C.noRestriction → C.retention = placement →
      (∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i)) →
      C.GeneratorsAt E ρ D →
      (D.recordOrder 0 = [] ∧ D.exogenousOrder 0 = List.ofFn C.retention.extra) →
      List.ofFn L.records = D.recordOrder D.shape.length →
      List.ofFn L.exogenous = D.exogenousOrder D.shape.length →
      C.structuralIndex s = 0 → (C.earlier_stage s).StoresOrdinary →
      RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
        E.field.core.realDomain →
      L.JacobianBound id L.anchor (C.hitScale ρ) loss →
      (∀ i c, C.changes[i]? = some c → C.validChange i c) →
      let profile := (D.ordered placement).withPowers p
      PrefixInvariant C profile ρ order ∧
        L.Bounds (C.hitScale ρ) order (profile.powers profile.shape.length) none := by
  let out := comparisonPowers order pw loss
  refine ⟨out, rfl, Powers.shrink_margin _ _, ?_⟩
  intro E C e r L ρ s lim unit agree full retain fixed generators data records extra start stored room inv valid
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
  · apply L.prefix_of_common_powers A jets lim unit agree full nonempty fixed generators
      initial last other final start stored
    intro j hj change
    obtain ⟨_, _, B, recs, exo⟩ := L.common_replacement agree.1 retain records extra full
      (Segment.positions_of_valid valid) start stored j hj change
    have sub := L.room_at_boundary final (fixed.mono L.assemble_anchor_of_free) unit le_rfl (j + 1)
    exact ⟨_, _, B, recs, exo, Segment.boundary_forward B fixed unit sub le_rfl⟩
  · change L.Bounds _ _ ((A.withPowers out).powers (A.withPowers out).shape.length) none
    rw [A.withPowers_last out nonempty]
    exact final

#print axioms family_profile_of_jacobians

end Hilbert16.CleanRoom.Layout
