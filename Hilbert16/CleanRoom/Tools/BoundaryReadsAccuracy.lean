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
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplacementAssignment
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AcrossBoundsAccuracy
import Hilbert16.CleanRoom.Tools.BoundaryReadsFamily
import Hilbert16.CleanRoom.Tools.InverseRecordImageCut
import Hilbert16.CleanRoom.Tools.RecordsAcrossAdded
import Hilbert16.CleanRoom.Tools.RoomAcross
import Hilbert16.CleanRoom.Tools.StoredRecordReads
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.UniformPrefixPowers
/-! # The common profile of a family with record accuracy

The common profile of a family, fixed before the member from its shape and its
retention, carries the bounds with record accuracy when the member also has
the room and the inverse records across the added free scales at one fixed
power. The image power of the profile is raised for that power only; the
source and derivative powers stay those of the profile without accuracy, so
the profile is still fixed before the accuracy.
Source: `05-elimination.tex:84–98,403–435,495–526,570–588,636–673,950–962`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I : Endpoint source}

namespace Layout

/-- Common numerical profile for a family of layouts with record accuracy, with
bounded readings at every boundary of each member in place of a stored start,
and the room and inverse records across the added free scales at a power fixed
with the profile. -/
theorem family_profile_of_jacobians_reads_across (D : PrefixData I) (placement : Retention X I)
    (order pw loss π : ℕ) (one : 1 ≤ order)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (nonempty : 0 < D.shape.length) :
    ∃ p : Powers, p.availableSource = pw ∧ pw < p.inverseSource ∧
      ∀ {E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r) (ρ : ℕ → ℝ) (precision : ℕ),
      Tendsto (C.hitScale ρ) atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) →
      D.agrees C → C.noRestriction → C.retention = placement →
      (∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i)) →
      C.GeneratorsAt E ρ D →
      (D.recordOrder 0 = [] ∧ D.exogenousOrder 0 = List.ofFn C.retention.extra) →
      List.ofFn L.records = D.recordOrder D.shape.length →
      List.ofFn L.exogenous = D.exogenousOrder D.shape.length →
      C.BoundaryReads →
      RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
        E.field.core.realDomain →
      L.JacobianBound id L.anchor (C.hitScale ρ) loss →
      (∀ i c, C.changes[i]? = some c → C.validChange i c) →
      L.RoomAcrossAdded (C.hitScale ρ) π →
      L.RecordsAcrossAdded (C.hitScale ρ) π precision →
      let profile := (D.ordered placement).withPowers p
      PrefixInvariant C profile ρ order ∧
        L.Bounds (C.hitScale ρ) order (profile.powers profile.shape.length) (some precision) := by
  let out := comparisonPowers order pw loss
  refine ⟨out.recordImage π, rfl, Powers.shrink_margin _ _, ?_⟩
  intro E C e r L ρ precision lim unit agree full retain fixed generators data records extra read room inv
    valid acrossRoom acrossRecords
  have final : L.Bounds (C.hitScale ρ) order out none :=
    inv.comparison (fixed.mono L.assemble_anchor_of_free) room lim unit order
  have accurate : L.Bounds (C.hitScale ρ) order (out.recordImage π) (some precision) :=
    final.accuracy_of_across one unit acrossRoom acrossRecords
  let Aₚ := D.ordered placement
  have initial : Aₚ.recordOrder 0 = [] ∧ Aₚ.exogenousOrder 0 = List.ofFn C.retention.extra :=
    ⟨(D.ordered_first placement).1.trans data.1, (D.ordered_first placement).2.trans data.2⟩
  have last : List.ofFn L.records = Aₚ.recordOrder Aₚ.shape.length :=
    records.trans (D.ordered_last placement).1.symm
  have other : List.ofFn L.exogenous = Aₚ.exogenousOrder Aₚ.shape.length :=
    extra.trans (D.ordered_last placement).2.symm
  refine ⟨?_, ?_⟩
  · apply L.prefix_of_common_powers_reads Aₚ jets lim unit agree full nonempty fixed generators
      initial last other accurate read
    intro j hj change
    obtain ⟨_, _, B, recs, exo⟩ := L.common_replacement_reads agree.1 retain records extra full
      (Segment.positions_of_valid valid) j hj change (read (j + 1) hj.le)
    have sub := L.room_at_boundary final (fixed.mono L.assemble_anchor_of_free) unit le_rfl (j + 1)
    exact ⟨_, _, B, recs, exo, Segment.boundary_forward B fixed unit sub le_rfl⟩
  · change L.Bounds _ _ ((Aₚ.withPowers (out.recordImage π)).powers
      (Aₚ.withPowers (out.recordImage π)).shape.length) _
    rw [Aₚ.withPowers_last _ nonempty]
    exact accurate

end Layout

#print axioms Layout.family_profile_of_jacobians_reads_across

end Hilbert16.CleanRoom
