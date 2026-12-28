import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.AllSites
import Hilbert16.CleanRoom.AssignedAt
import Hilbert16.CleanRoom.AssignedPrefix
import Hilbert16.CleanRoom.AssignedResult
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.AuxiliaryStore
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.CenterOrders
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.ChronologicalCounts
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.ComparisonInterior
import Hilbert16.CleanRoom.ComparisonRow
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CorrectedInputs
import Hilbert16.CleanRoom.DivisorSite
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.FinalSelection
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.FrontShapes
import Hilbert16.CleanRoom.GeneratedCharges
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.IntervalCalls
import Hilbert16.CleanRoom.LastCompleted
import Hilbert16.CleanRoom.Lift
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LiftedEstimates
import Hilbert16.CleanRoom.LiftedThrough
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.MatchesThrough
import Hilbert16.CleanRoom.MonomialProducts
import Hilbert16.CleanRoom.OrderedPrefix
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PairedPrefix
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.PrefixTests
import Hilbert16.CleanRoom.PromotionThreshold
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.ReadsRoom
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.ReplayLayout
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedMatches
import Hilbert16.CleanRoom.SelectedRegular
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.SelectionFree
import Hilbert16.CleanRoom.SingleLiftJacobians
import Hilbert16.CleanRoom.StablePrefix
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoredFactors
import Hilbert16.CleanRoom.StoredStart
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.CutsKeepSlices
/-! # The lift of a completed chronological assignment

At the last comparison use the computed auxiliary stores to account
for the divisors, even for an unconditioned promotion. In the conditioned
case the actual retained inputs, placements of residuals and final
inverse estimates give the entire prefix invariant.
Source: `05-elimination.tex:233–252,254–332,334–400,413–435,649–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy budget B : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L} {old : Powers}

theorem keeps.profile {V : Segment X I E} {e' r' : ℕ} {M : Layout V e' r'} {out : Powers}
    (calculus : Packages.FormulaPacketClosure source) (kept : R.keeps M)
    (placed : R.Chronological V) (save : V.StoredStart)
    (valid : ∀ i c, V.changes[i]? = some c → V.validChange i c)
    (fixed : ∀ᶠ i in atTop, ∀ j,
      V.atStart (E.anchors.point i) (Fin.natAdd I.n (V.retention.free j)) =
        X.anchors.point (V.index i) (Fin.natAdd X.n j))
    (charges : moderateOutput V R.ambientReferenceTransverse)
    (bounds : M.Bounds (V.hitScale R.ambientReferenceTransverse) order out none) :
    ∃ profile : PrefixData I, PrefixInvariant V profile R.ambientReferenceTransverse order ∧
      profile.powers profile.shape.length = out := by
  obtain ⟨s, _, start, stored, _⟩ := save
  obtain ⟨time, layout⟩ := kept
  obtain ⟨_, full, pos⟩ := placed.counts
  have align := R.alignedTransverse layout
  obtain ⟨_, _, _, _, strict, _⟩ := layout
  obtain ⟨unit, lim⟩ := R.reference_scale calculus
  have decay : Tendsto (V.hitScale R.ambientReferenceTransverse) atTop (𝓝 0) := by
    rw [Segment.hitScale, align]
    exact lim.comp strict.tendsto_atTop
  have small : ∀ᶠ i in atTop, 0 < V.hitScale R.ambientReferenceTransverse i ∧
      V.hitScale R.ambientReferenceTransverse i ≤ 1 := by
    rw [Segment.hitScale, align]
    exact strict.tendsto_atTop.eventually unit
  obtain ⟨profile, ok, powers, _, _⟩ := M.profile_of_terminal_bounds_of_sites
    (V.admitted_sites_of_calculus calculus) calculus.2.2.2 decay small
    full pos fixed ((V.chargesAtHits_iff _).mpr charges) start stored bounds valid
  exact ⟨profile, ok, powers⟩

variable {centers : ℕ → Endpoint source} {blocks : ∀ a, Segment Y J (centers a)}
  {layouts : ∀ a, Layout (blocks a) e r} {family : ∀ a, LiftRequest X I (layouts a)}
  {a : ℕ}

set_option maxHeartbeats 3200000 in
theorem assignedPrefix.lifted (calculus : Packages.FormulaPacketClosure source)
    (moderate : (family a).Moderate old order)
    (unit : ∀ δ ∈ ((family a).width.unit.exposed I.instructions).exponents,
      (family a).admissibleOrder δ)
    (done : (family a).assignedPrefix (liftRadius old) B order accuracy (blocks a).changes.length budget)
    (paid : liftBudget old order accuracy ≤ budget) :
    Reached source (Lifted family a old (fun _ => liftRadius old) (fun _ => liftRadius old)
      order accuracy (promotionThreshold old order)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, H, V, O, dim, time, slot, offset, depth,
    lift, matched, tests, current⟩ := done
  rw [(blocks a).stage_last] at current
  obtain ⟨_, _, p, proj, values⟩ := current
  have ordered := lift.2.2.2.1
  have row := values.row.boundary (V := V) ordered.1 ordered.2.1
  obtain ⟨T', m', k', n', d', F', b', Y', B', H', W, e', r', M, tail, kept, selection, compare,
    tubes, valid, stored, lower, estimate⟩ :=
    lifted_estimates calculus moderate lift row paid a
  have args := selection.arguments_of_rooms (W.site_rooms_of_calculus calculus) lift.2.2.2.2.2.1
    tail matched tests values.mono values.assigned.1
  have start := lift.2.2.2.2.2.2.1
  have fixed := selection.original_free moderate.1.1 start tail row
  have charges := selection.moderate_output calculus moderate unit start tail values.inside values.generated
  refine ⟨T', m', k', n', d', F', b', Y', B', H', W, e', r', M, kept, compare, tubes,
    args, valid, fun _ => charges, lower, ?_⟩
  intro active
  obtain ⟨bounds, corrected⟩ := estimate (active.imp_right fun h => ⟨h.1, h.2 a⟩)
  obtain ⟨profile, ok, powers⟩ := kept.profile calculus compare.1 stored valid fixed charges bounds
  refine ⟨profile, ok, ?_⟩
  rw [powers]
  exact ⟨bounds, corrected⟩

#print axioms keeps.profile
#print axioms assignedPrefix.lifted

end Hilbert16.CleanRoom.LiftRequest
