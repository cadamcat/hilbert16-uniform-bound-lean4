import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryInputs
import Hilbert16.CleanRoom.BoundaryPositions
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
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
import Hilbert16.CleanRoom.SingleLiftBounds
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TrackedRegime
/-! # A prefix profile from the inverse Jacobian estimates

Use the final source room and the inverse Jacobian of the terminal
layout. At each earlier replacement the transported source ball
and the actual positions give the forward estimates directly.
Source: `05-elimination.tex:184–229,383–435,495–526,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : Endpoint source}

def ProfileOfTerminalBounds {I E : Endpoint source} {C : Segment X I E}
    {e r s order : ℕ} (L : Layout C e r) {ρ : ℕ → ℝ} {out : Powers}
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (full : C.noRestriction) (nonempty : 0 < C.shape.length)
    (fixed : ∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
      X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (charges : C.chargesAtHits ρ) (start : C.structuralIndex s = 0)
    (stored : (C.earlier_stage s).StoresOrdinary)
    (final : L.Bounds (C.hitScale ρ) order out none)
    (valid : ∀ i c, C.changes[i]? = some c → C.validChange i c) : Prop :=
  ∃ D : PrefixData I, PrefixInvariant C D ρ order ∧ D.powers D.shape.length = out ∧
      List.ofFn L.records = D.recordOrder D.shape.length ∧
      List.ofFn L.exogenous = D.exogenousOrder D.shape.length

theorem profile_of_terminal_bounds_of_sites {I E : Endpoint source} {C : Segment X I E}
    {e r s order : ℕ} (L : Layout C e r) {ρ : ℕ → ℝ} {out : Powers}
    (sites : C.AdmittedSites)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (full : C.noRestriction) (nonempty : 0 < C.shape.length)
    (fixed : ∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
      X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (charges : C.chargesAtHits ρ) (start : C.structuralIndex s = 0)
    (stored : (C.earlier_stage s).StoresOrdinary)
    (final : L.Bounds (C.hitScale ρ) order out none)
    (valid : ∀ i c, C.changes[i]? = some c → C.validChange i c) :
    ∃ D : PrefixData I, PrefixInvariant C D ρ order ∧ D.powers D.shape.length = out ∧
      List.ofFn L.records = D.recordOrder D.shape.length ∧
      List.ofFn L.exogenous = D.exogenousOrder D.shape.length := by
  refine L.single_lift_profile_of_sites sites jets lim unit full nonempty fixed charges final start stored ?_
  intro j hj change
  obtain ⟨_, _, B, atLast⟩ :=
    L.at_replacement full (Segment.positions_of_valid valid) start stored j hj change
  have sub := L.room_at_boundary final (fixed.mono L.assemble_anchor_of_free) unit le_rfl (j + 1)
  refine ⟨(out, List.ofFn B.records, List.ofFn B.exogenous),
    ⟨_, _, B, rfl, rfl, Segment.boundary_forward B fixed unit sub le_rfl⟩, le_rfl, ?_⟩
  intro last
  rw [(atLast last).1, (atLast last).2]

def ProfileOfJacobians (order pw loss : ℕ) : Prop :=
  ∃ p : Powers, p.availableSource = pw ∧ pw < p.inverseSource ∧
      ∀ {I E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
        (ρ : ℕ → ℝ) (s : ℕ),
      (∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point) →
      Tendsto (C.hitScale ρ) atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) →
      C.noRestriction → 0 < C.shape.length →
      (∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i)) →
      C.chargesAtHits ρ → C.structuralIndex s = 0 → (C.earlier_stage s).StoresOrdinary →
      RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
        E.field.core.realDomain →
      L.JacobianBound id L.anchor (C.hitScale ρ) loss →
      (∀ i c, C.changes[i]? = some c → C.validChange i c) →
      ∃ D : PrefixData I, PrefixInvariant C D ρ order ∧ D.powers D.shape.length = p ∧
        List.ofFn L.records = D.recordOrder D.shape.length ∧
        List.ofFn L.exogenous = D.exogenousOrder D.shape.length ∧
        L.Bounds (C.hitScale ρ) order p none

theorem profile_of_jacobians_of_sites (order pw loss : ℕ) :
    ∃ p : Powers, p.availableSource = pw ∧ pw < p.inverseSource ∧
      ∀ {I E : Endpoint source} {C : Segment X I E} {e r : ℕ} (L : Layout C e r)
        (ρ : ℕ → ℝ) (s : ℕ),
      C.AdmittedSites → (∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point) →
      Tendsto (C.hitScale ρ) atTop (𝓝 0) →
      (∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) →
      C.noRestriction → 0 < C.shape.length →
      (∀ᶠ a in atTop, ∀ i, C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i)) →
      C.chargesAtHits ρ → C.structuralIndex s = 0 → (C.earlier_stage s).StoresOrdinary →
      RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
        E.field.core.realDomain →
      L.JacobianBound id L.anchor (C.hitScale ρ) loss →
      (∀ i c, C.changes[i]? = some c → C.validChange i c) →
      ∃ D : PrefixData I, PrefixInvariant C D ρ order ∧ D.powers D.shape.length = p ∧
        List.ofFn L.records = D.recordOrder D.shape.length ∧
        List.ofFn L.exogenous = D.exogenousOrder D.shape.length ∧
        L.Bounds (C.hitScale ρ) order p none := by
  refine ⟨comparisonPowers order pw loss, rfl, Powers.shrink_margin _ _, ?_⟩
  intro I E C e r L ρ s sites jets lim unit full nonempty fixed charges start stored room inv valid
  have final := inv.comparison (fixed.mono L.assemble_anchor_of_free) room lim unit order
  obtain ⟨D, ok, size, recs, exo⟩ :=
    L.profile_of_terminal_bounds_of_sites sites jets lim unit full nonempty fixed charges start stored final valid
  exact ⟨D, ok, size, recs, exo, final⟩

#print axioms profile_of_terminal_bounds_of_sites
#print axioms profile_of_jacobians_of_sites

end Hilbert16.CleanRoom.Layout
