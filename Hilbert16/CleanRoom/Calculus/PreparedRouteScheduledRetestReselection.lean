import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixReselect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixSelect
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReselection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedPath
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Retaining a complete matched calculation after a single initial selection -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {B : PacketRegimeWitness P.core} {source : RootCertificate P B}
  {E D : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  {sub t : ℕ → ℕ} {C : PacketRegimeWitness (D.slots 0).core}
  (J : ScheduledPreparedChain source D.oldFree D.slots C) (chart : J.rootMap = D.chain.rootMap)

/-- Slot comparisons that concern the actual fields are unchanged when
only the incoming history and reference sequence are restricted. -/
def StableUnderSelection (compare : SlotComparison source) : Prop :=
  ∀ (U W : ScheduledPreparedEndpoint source) (g : ScheduledPreparedRetention U W)
    (C : PacketRegimeWitness (W.slots 0).core)
    (H : ScheduledPreparedChain source W.oldFree W.slots C)
    (chart : H.rootMap = W.chain.rootMap), ∀ i,
      compare U W g i → compare U H.endpoint (g.selectedCopy H chart) i

/-- Reselect the refined chart alone. The old positions remain
literally the prescribed positions and the old endpoint is unchanged.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269,387–400`. -/
theorem chronological_reselect {compare : SlotComparison source}
    (prior : p.Chronological sub compare) (stable : StableUnderSelection compare)
    (ht : StrictMono t) :
    ∃ (C : PacketRegimeWitness (D.slots 0).core) (J : ScheduledPreparedChain source D.oldFree D.slots C)
      (chart : J.rootMap = D.chain.rootMap),
      C.point = D.anchors.point ∘ t ∧ J.index = D.chain.index ∘ t ∧ J.initial = D.chain.initial ∧
        (∀ q, D.chain.FixedFreeAlong (t ∘ q) → J.FixedFreeAlong q) ∧
        (p.selectedCopy J chart).Chronological (sub ∘ t) compare := by
  obtain ⟨same, passive, skip, bound, leading, positions⟩ := prior
  obtain ⟨C, J, copy⟩ := D.chain.reselect skip bound leading t ht
  have stage := p.sameStage_selectedCopy J copy.chart same ht copy.points copy.clock
  refine ⟨C, J, copy.chart, copy.points, copy.clock, copy.initial, copy.fixed,
    ⟨stage.strict, stage.anchors, stage.clock, stage.common,
      fun i => stable E D p C J copy.chart i (stage.arrays i)⟩, passive, 1, le_rfl,
    fun _ => copy.path.first, ?_⟩
  refine combine_lists positions copy.path.positions ?_
  intro i I K L old new a c
  have len : K.before.path.length = skip + I.before.path.length := by
    rw [List.getElem?_drop] at new
    rw [Route.ScheduledPositions.index (E := D) new, Route.ScheduledPositions.index (E := E) old]
  obtain ⟨C', G, rfl, points, chart, clock, children⟩ := c
  obtain ⟨g, seq, matched, insert, instruction, timing, tree, inputs⟩ := a
  have current := g.sameStage_selectedCopy G chart matched (K.strict.comp ht) points clock
  refine ⟨g.selectedCopy G chart, seq ∘ K.index ∘ t,
    ⟨current.strict, current.anchors, current.clock, current.common,
      fun i => stable _ _ g C' G chart i (current.arrays i)⟩,
    ⟨insert.1, insert.2.1, insert.2.2.1, insert.2.2.2⟩, instruction,
    ht.tendsto_atTop.eventually timing,
    tree.reselect len (K.strict.comp ht) points children chart, ?_⟩
  change ∀ᶠ a in atTop, ∀ᶠ x in 𝓝 (C.point a), g.project (K.input x) = I.input (p.project x)
  rw [copy.points]
  exact ht.tendsto_atTop.eventually inputs

/-- On a further tail of any prescribed cofinal sequence the matched
anchors project literally and the physical clocks agree at every index.
The old history has the same instructions at the same positions.
Source: `04-calculus.tex:1121–1135`; `05-elimination.tex:254–269,387–400`. -/
theorem reselect_literal {compare : SlotComparison source}
    (prior : p.Chronological sub compare) (stable : StableUnderSelection compare)
    (ht : StrictMono t) :
    ∃ (N : ℕ) (C : PacketRegimeWitness (D.slots 0).core) (J : ScheduledPreparedChain source D.oldFree D.slots C)
      (chart : J.rootMap = D.chain.rootMap),
      let s := fun a => t (a + N)
      C.point = D.anchors.point ∘ s ∧ J.index = D.chain.index ∘ s ∧ J.initial = D.chain.initial ∧
        (∀ q, D.chain.FixedFreeAlong (s ∘ q) → J.FixedFreeAlong q) ∧
        (p.selectedCopy J chart).Chronological (sub ∘ s) compare ∧
        ∀ a, p.project (C.point a) = E.anchors.point (sub (s a)) ∧
          J.index a = E.chain.index (sub (s a)) := by
  obtain ⟨N, aligned⟩ :=
    eventually_atTop.mp (ht.tendsto_atTop.eventually (prior.1.anchors.and prior.1.clock))
  let s := fun a => t (a + N)
  have hs : StrictMono s := fun _ _ h => ht (Nat.add_lt_add_right h _)
  obtain ⟨C, J, chart, points, clock, init, fixFree, paired⟩ := p.chronological_reselect prior stable hs
  refine ⟨N, C, J, chart, points, clock, init, fixFree, paired, fun a => ?_⟩
  rw [points, clock]
  exact aligned (a + N) (Nat.le_add_left _ _)

theorem stable_arrays : StableUnderSelection (source := source) (fun _ _ g => g.arrays) :=
  fun _ _ _ _ _ _ _ h => h

theorem stable_leading : StableUnderSelection (source := source) (fun _ _ g => g.LeadingComparison) :=
  fun _ _ _ _ _ _ _ h => ⟨h.limits, h.vanishing, h.first⟩

theorem stable_zero : StableUnderSelection (source := source) (fun _ _ g => g.zeroCoefficients) :=
  fun _ _ _ _ _ _ _ h => h

#print axioms reselect_literal
#print axioms stable_arrays
#print axioms stable_leading
#print axioms stable_zero
#print axioms chronological_reselect

end Hilbert16.CleanRoom.ScheduledPreparedRetention
