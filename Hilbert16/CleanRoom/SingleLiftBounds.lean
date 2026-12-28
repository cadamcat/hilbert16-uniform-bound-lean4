import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplacementAssignment
import Hilbert16.CleanRoom.ReplacementBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SingleProfile
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
/-! # The profile for the estimates of an individual lift

The estimates at genuine replacements give entries of the structural
list. At each intervening store use the estimates at its preceding
replacement. The displayed square supplies the endpoint entries.
Source: `05-elimination.tex:233–245,408–435,495–526,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E}

abbrev Segment.Entry (I : Endpoint source) :=
  Powers × List (Fin (I.n + I.k)) × List (Fin (I.n + I.k))

def Segment.estimate (C : Segment X I E) (ρ : ℕ → ℝ) (order j : ℕ)
    (entry : Segment.Entry I) : Prop :=
  ∃ (e r : ℕ) (M : Layout (C.atBoundary j) e r),
    List.ofFn M.records = entry.2.1 ∧ List.ofFn M.exogenous = entry.2.2 ∧
    M.forwardAt ((C.stage j).indexAt E (C.stage_earlier j))
      (fun a l => C.hitAt (C.stage j) (C.stage_earlier j) a (M.perm (Fin.castAdd X.k l)))
      (C.hitScale ρ) order entry.1

def Layout.SingleLiftProfile (L : Layout C e r)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    {ρ : ℕ → ℝ} {order s : ℕ} {accuracy : Option ℕ} {final : Powers}
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (full : C.noRestriction) (nonempty : 0 < C.shape.length)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (charges : C.chargesAtHits ρ)
    (bounds : L.Bounds (C.hitScale ρ) order final accuracy)
    (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary)
    (changes : ∀ j, j + 1 < C.changes.length → C.Replaces j →
      ∃ v : Segment.Entry I, C.estimate ρ order (j + 1) v ∧
        final.availableSource ≤ v.1.availableSource ∧
        (C.structuralIndex (j + 1) = C.shape.length →
          v = (final, List.ofFn L.records, List.ofFn L.exogenous))) : Prop :=
  ∃ D : PrefixData I, PrefixInvariant C D ρ order ∧ D.powers D.shape.length = final ∧
      List.ofFn L.records = D.recordOrder D.shape.length ∧
      List.ofFn L.exogenous = D.exogenousOrder D.shape.length

theorem Layout.single_lift_profile_of_sites (L : Layout C e r) (sites : C.AdmittedSites)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    {ρ : ℕ → ℝ} {order s : ℕ} {accuracy : Option ℕ} {final : Powers}
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (full : C.noRestriction) (nonempty : 0 < C.shape.length)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (charges : C.chargesAtHits ρ)
    (bounds : L.Bounds (C.hitScale ρ) order final accuracy)
    (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary)
    (changes : ∀ j, j + 1 < C.changes.length → C.Replaces j →
      ∃ v : Segment.Entry I, C.estimate ρ order (j + 1) v ∧
        final.availableSource ≤ v.1.availableSource ∧
        (C.structuralIndex (j + 1) = C.shape.length →
          v = (final, List.ofFn L.records, List.ofFn L.exogenous))) :
    ∃ D : PrefixData I, PrefixInvariant C D ρ order ∧ D.powers D.shape.length = final ∧
      List.ofFn L.records = D.recordOrder D.shape.length ∧
      List.ofFn L.exogenous = D.exogenousOrder D.shape.length := by
  let pw := final.availableSource + 1
  let initial : Segment.Entry I := (Powers.start pw, [], List.ofFn C.retention.extra)
  let last : Segment.Entry I := (final, List.ofFn L.records, List.ofFn L.exogenous)
  obtain ⟨entry, first, endValue, margins, fits⟩ :=
    C.assign_replacements initial last nonempty (fun j => C.estimate ρ order (j + 1))
      (fun v => final.availableSource ≤ v.1.availableSource) le_rfl changes
  let D := C.singleProfile (fun i => (entry i).1) (fun i => (entry i).2.1)
    (fun i => (entry i).2.2)
  have he : D.powers D.shape.length = final := congrArg Prod.fst endValue
  have hr : List.ofFn L.records = D.recordOrder D.shape.length :=
    (congrArg (fun v => v.2.1) endValue).symm
  have hx : List.ofFn L.exogenous = D.exogenousOrder D.shape.length :=
    (congrArg (fun v => v.2.2) endValue).symm
  have data : D.recordOrder 0 = [] ∧ D.exogenousOrder 0 = List.ofFn C.retention.extra ∧
      D.powers 0 = Powers.start pw :=
    ⟨congrArg (fun v => v.2.1) first, congrArg (fun v => v.2.2) first, congrArg Prod.fst first⟩
  refine ⟨D, ?_, he, hr, hx⟩
  refine L.prefix_of_replacements (accuracy := accuracy) jets lim unit
    (C.singleProfile_agrees_of_sites _ _ _ sites) full fixed
    (C.singleProfile_generators _ _ _ charges) (Nat.succ_pos _) data ?_ hr hx ?_ start stored ?_ ?_
  · rw [he]
    exact Nat.le_succ _
  · rw [he]
    exact bounds
  · intro i hi _
    rw [he]
    exact margins i hi
  · intro j hj c eq active
    apply (C.completed_iff_layout (j + 1) fixed).mpr
    exact fits j hj ⟨c, eq, active⟩

#print axioms Layout.single_lift_profile_of_sites

end Hilbert16.CleanRoom
