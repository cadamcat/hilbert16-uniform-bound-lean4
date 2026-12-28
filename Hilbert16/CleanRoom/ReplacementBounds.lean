import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActiveBoundaries
import Hilbert16.CleanRoom.AnalyticSites
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.BoundaryTransfer
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialStretch
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplacementPositions
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The uniform estimates at structural changes suffice

Only actual changes of coordinates require new estimates. Their number
is fixed before choosing the Taylor depths. Between changes the same
forward estimates apply on the selected common room. All
extra ordinary inputs used as records are read from their stored slots.
Source: `05-elimination.tex:408–435,495–526,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Layout

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {D : PrefixData I}

theorem prefix_of_replacements (L : Layout C e r)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    {ρ : ℕ → ℝ} {order pw s : ℕ} {accuracy : Option ℕ}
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
    (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary)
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
      exact (ih lj positive).transfer (C.sameInputs_step step hs) index
        (C.stored_at_positive start stored pos) fixed unit le' (room _)

#print axioms prefix_of_replacements

end Hilbert16.CleanRoom.Layout
