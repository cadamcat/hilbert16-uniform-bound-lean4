import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Copying the retained names after a selection -/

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

/-- A reselected copy uses the same slot and coordinate names at this stage. -/
def selectedCopy : ScheduledPreparedRetention E J.endpoint where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot
  zero := p.zero
  base := p.base
  original := by
    intro i
    change p.node (E.chain.rootMap.oldNode i) = J.rootMap.oldNode i
    rw [chart]
    exact p.original i
  originalFree := p.originalFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

theorem sameStage_selectedCopy {compare : Fin (E.d + 1) → Prop}
    (prior : p.SameStage sub compare) (ht : StrictMono t)
    (points : C.point = D.anchors.point ∘ t) (clock : J.index = D.chain.index ∘ t) :
    (p.selectedCopy J chart).SameStage (sub ∘ t) compare := by
  refine ⟨prior.strict.comp ht, ?_, ?_, ?_, prior.arrays⟩
  · change ∀ᶠ a in atTop, p.project (C.point a) = E.anchors.point ((sub ∘ t) a)
    rw [points]
    exact ht.tendsto_atTop.eventually prior.anchors
  · change ∀ᶠ a in atTop, J.index a = E.chain.index ((sub ∘ t) a)
    rw [clock]
    exact ht.tendsto_atTop.eventually prior.clock
  · obtain ⟨r, hr, room⟩ := prior.common
    refine ⟨r, hr, ?_⟩
    filter_upwards [ht.tendsto_atTop.eventually room] with a ha
    obtain ⟨ε, positive, checks⟩ := ha
    refine ⟨ε, positive, fun x ordinary free => ?_⟩
    change dist (D.field.freeInput x) (D.field.freeInput (C.point a)) < ε at free
    rw [points] at free
    have read := checks x ordinary free
    refine ⟨read.target, read.original, ?_, read.scale, read.value⟩
    change J.rootMap.map x = E.chain.rootMap.map (p.project x)
    rw [chart]
    exact read.map

#print axioms sameStage_selectedCopy

end Hilbert16.CleanRoom.ScheduledPreparedRetention
