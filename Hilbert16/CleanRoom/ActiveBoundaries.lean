import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.GeneratorRoom
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.Identity
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixBuild
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
/-! # The common estimates after discarding the initial stores

The number of stores before the first actual coordinate change can
vary with the Taylor accuracy. The whole initial stretch uses a single
source exponent and the same identity square. Its radius is obtained
from the displayed endpoint. Every later structural position uses its
prescribed entry in the profile.
Source: `05-elimination.tex:408–435,495–526,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {D : PrefixData I}

theorem Segment.Hits.fixed_inputs (hits : C.Hits) (a : ℕ) (i : Fin X.k) :
    C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
      X.anchors.point (C.index a) (Fin.natAdd X.n i) := by
  rw [← hits.exact_hit a, Segment.input, Retention.project, Fin.append_right]

theorem Layout.prefix_of_active (L : Layout C e r)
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
    (active : ∀ j, j < C.changes.length → 0 < C.structuralIndex j → C.Completed j ρ order D) :
    PrefixInvariant C D ρ order := by
  have center := fixed.mono (L.assemble_anchor_of_free)
  have room := L.room_at_boundary bounds center unit le
  have start : C.HitRoom I C.earlier ρ (D.powers 0).availableSource := by
    have h : ∃ tail : (C.stage 0).Earlier E, C.HitRoom (C.stage 0) tail ρ pw :=
      ⟨C.stage_earlier 0, room 0⟩
    rw [C.stage_zero] at h
    obtain ⟨_, h⟩ := h
    rw [data.2.2]
    exact h
  have gen := C.generatorRoom_of_hits jets lim (unit.mono fun _ h => h.1)
    (by rw [data.2.2]; exact power) generators start order
  refine PrefixInvariant.of_completed unit agree full gen generators fun j hj => ?_
  rcases hj.lt_or_eq with lt | rfl
  · rcases Nat.eq_zero_or_pos (C.structuralIndex j) with zero | pos
    · exact Segment.completed_initial hj zero fixed data (room j)
    · exact active j lt pos
  · exact L.completed_last agree.1 record extra center bounds

#print axioms Segment.Hits.fixed_inputs
#print axioms Layout.prefix_of_active

end Hilbert16.CleanRoom
