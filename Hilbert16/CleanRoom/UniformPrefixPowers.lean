import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.ReplacementAssignment
import Hilbert16.CleanRoom.ReplacementBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedCenter
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
/-! # Common numerical powers for the structural profile

Use one prescribed source exponent and a common upper bound for
the final inverse Jacobian loss. The identity square before the first
replacement can use any positive larger source exponent. Changes in
Taylor depth leave the prescribed equation germs and the bookkeeping
of records unchanged.
Source: `05-elimination.tex:403–435,495–506,570–588,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} (D : PrefixData I)

def PrefixData.withPowers (p : Powers) : PrefixData I :=
  { D with powers := fun j => if j = 0 then Powers.start (p.availableSource + 1) else p }

theorem PrefixData.withPowers_at {j : ℕ} (p : Powers) (pos : 0 < j) :
    (D.withPowers p).powers j = p := ite_eq_right pos.ne'

theorem PrefixData.withPowers_last (p : Powers) (pos : 0 < D.shape.length) :
    (D.withPowers p).powers (D.withPowers p).shape.length = p :=
  D.withPowers_at p pos

theorem Layout.prefix_of_common_powers (L : Layout C e r)
    (jets : ∀ X : Endpoint source, NearBackgroundJets X.field X.anchors.point)
    {ρ : ℕ → ℝ} {order s : ℕ} {p : Powers} {accuracy : Option ℕ}
    (lim : Tendsto (C.hitScale ρ) atTop (𝓝 0))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (agree : D.agrees C) (full : C.noRestriction) (nonempty : 0 < D.shape.length)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (generators : C.GeneratorsAt E ρ D)
    (data : D.recordOrder 0 = [] ∧ D.exogenousOrder 0 = List.ofFn C.retention.extra)
    (record : List.ofFn L.records = D.recordOrder D.shape.length)
    (extra : List.ofFn L.exogenous = D.exogenousOrder D.shape.length)
    (bounds : L.Bounds (C.hitScale ρ) order p accuracy)
    (start : C.structuralIndex s = 0) (stored : (C.earlier_stage s).StoresOrdinary)
    (change : ∀ j, j + 1 < C.changes.length → C.Replaces j →
      ∃ (e' r' : ℕ) (M : Layout (C.atBoundary (j + 1)) e' r'),
        List.ofFn M.records = D.recordOrder (C.structuralIndex (j + 1)) ∧
        List.ofFn M.exogenous = D.exogenousOrder (C.structuralIndex (j + 1)) ∧
        M.forwardAt ((C.stage (j + 1)).indexAt E (C.stage_earlier (j + 1)))
          (fun a l => C.hitAt (C.stage (j + 1)) (C.stage_earlier (j + 1)) a
            (M.perm (Fin.castAdd X.k l))) (C.hitScale ρ) order p) :
    PrefixInvariant C (D.withPowers p) ρ order := by
  have last := D.withPowers_last p nonempty
  refine L.prefix_of_replacements (accuracy := accuracy) jets lim unit agree full fixed
    generators (Nat.succ_pos p.availableSource) ⟨data.1, data.2, rfl⟩ ?_ record extra ?_ start
    stored ?_ ?_
  · rw [last]
    exact Nat.le_succ _
  · rw [last]
    exact bounds
  · intro j pos _
    rw [last, D.withPowers_at p pos]
  · intro j hj c eq active
    have rep : C.Replaces j := ⟨c, eq, active⟩
    obtain ⟨e', r', M, recs, exo, estimate⟩ := change j hj rep
    apply (C.completed_iff_layout _ fixed).mpr
    rw [D.withPowers_at p (C.replaces_positive rep)]
    exact ⟨e', r', M, recs, exo, estimate⟩

#print axioms PrefixData.withPowers_last
#print axioms Layout.prefix_of_common_powers

end Hilbert16.CleanRoom
