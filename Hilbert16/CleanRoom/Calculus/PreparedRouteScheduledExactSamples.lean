import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestReselection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Exact physical readings at the selected samples -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {s : ℕ → ℕ}

/-- Projection, physical time and every real reading hold at the
very same selected points. Source: `04-calculus.tex:1121–1133`;
`05-elimination.tex:254–269,387–400`. -/
structure ExactSamples (s : ℕ → ℕ) : Prop where
  hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (s a)
  clock : ∀ a, D.chain.index a = E.chain.index (s a)
  read : ∀ a, p.AtPoint (D.anchors.point a)

variable {p} in
theorem ExactSamples.through (exactSamples : p.ExactSamples s) (h : E.chain.Through) :
    D.chain.Through := by
  intro a
  exact (exactSamples.read a).map.trans
    ((congrArg E.chain.rootMap.map (exactSamples.hit a)).trans
      ((h (s a)).trans (congrArg B.point (exactSamples.clock a)).symm))

variable {p} in
theorem ExactSamples.scalar (exactSamples : p.ExactSamples s) (a : ℕ) (i : Fin (E.d + 1)) :
    (D.slots (p.slot i)).value (D.anchors.point a) = (E.slots i).value (E.anchors.point (s a)) :=
  ((exactSamples.read a).value i).trans (congrArg (E.slots i).value (exactSamples.hit a))

variable {p} in
theorem ExactSamples.scale (exactSamples : p.ExactSamples s) (a : ℕ) (i : Fin E.m) :
    D.field.scale (D.anchors.point a) (p.node i) = E.field.scale (E.anchors.point (s a)) i :=
  ((exactSamples.read a).scale i).trans (congrArg (fun x => E.field.scale x i) (exactSamples.hit a))

/-- Select the tail inside the common product before replaying the
refined history. This adds no instruction to the old calculation.
Source: `04-calculus.tex:1121–1137`; `05-elimination.tex:254–269,387–400`. -/
theorem reselect_exact {compare : SlotComparison source}
    (prior : p.Chronological s compare) (stable : StableUnderSelection compare) :
    ∃ (N : ℕ) (C : PacketRegimeWitness (D.slots 0).core) (J : ScheduledPreparedChain source D.oldFree D.slots C)
      (chart : J.rootMap = D.chain.rootMap),
      let t := fun a => a + N
      C.point = D.anchors.point ∘ t ∧ J.index = D.chain.index ∘ t ∧ J.initial = D.chain.initial ∧
        (∀ q, D.chain.FixedFreeAlong (t ∘ q) → J.FixedFreeAlong q) ∧
        (p.selectedCopy J chart).Chronological (s ∘ t) compare ∧
        (p.selectedCopy J chart).ExactSamples (s ∘ t) := by
  obtain ⟨r, hr, room⟩ := prior.1.common
  have inside : ∀ᶠ a in atTop, p.AtPoint (D.anchors.point a) := by
    filter_upwards [room, D.anchors.ordinary_converges.eventually (ball_mem_nhds D.b hr)] with a ha near
    obtain ⟨ε, positive, checks⟩ := ha
    exact checks _ (mem_ball.mp near) (by rwa [dist_self])
  obtain ⟨N, late⟩ := eventually_atTop.mp (prior.1.anchors.and (prior.1.clock.and inside))
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have ok (a : ℕ) := late (t a) (Nat.le_add_left _ _)
  obtain ⟨C, J, chart, points, clock, init, fixFree, whole⟩ := p.chronological_reselect prior stable ht
  refine ⟨N, C, J, chart, points, clock, init, fixFree, whole, ⟨?_, ?_, ?_⟩⟩
  · intro a
    change p.project (C.point a) = E.anchors.point (s (t a))
    rw [points]
    exact (ok a).1
  · exact fun a => (congrFun clock a).trans (ok a).2.1
  · intro a
    change (p.selectedCopy J chart).AtPoint (C.point a)
    rw [points]
    have read := (ok a).2.2
    refine ⟨read.target, read.original, ?_, read.scale, read.value⟩
    change J.rootMap.map (D.anchors.point (t a)) = E.chain.rootMap.map (p.project (D.anchors.point (t a)))
    rw [chart]
    exact read.map

#print axioms ExactSamples.through
#print axioms ExactSamples.scalar
#print axioms ExactSamples.scale
#print axioms reselect_exact

end Hilbert16.CleanRoom.ScheduledPreparedRetention
