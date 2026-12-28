import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledStoredFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The retained chart after storing a formula -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Metric Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k M N K d : ℕ} {F : FlagSignature m k} {G : FlagSignature M K}
  {b : Space n} {c : Space N} {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X : ScheduledPreparedEndpoint source}
  {free : Fin k ↪o Fin K} {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}

variable (H : ScheduledPreparedChain source free Y B) (p : ScheduledPreparedRetention X H.endpoint)
  {f : PacketFormula (d + 1) N M K} (valid : Stage.wellFormed Y B f)
  (read : ScheduledPreparedState.Reading Y B (value Y f))
  (positive : (read.next.fields read.slot).Positive)

/-- A stored formula adds its scalar slot while the retained coordinates
and old slots still read the same chart. Source: `04-calculus.tex:223–241,1121–1135`. -/
def afterStore : ScheduledPreparedRetention X (H.absorb f valid read positive).endpoint where
  node := p.node
  free := p.free
  ordinary := p.ordinary
  slot := p.slot.trans Fin.castSuccOrderEmb
  zero := by
    change (p.slot 0).castSucc = 0
    rw [p.zero]
    rfl
  base := p.base
  original := p.original
  originalFree := p.originalFree
  freeNode := p.freeNode
  dependent := p.dependent
  coefficients := p.coefficients
  unused := p.unused

/-- The retained identities on a common real input survive the actual
storage cut at that input. Source: `04-calculus.tex:223–241,1121–1135`. -/
theorem afterStore_atPoint {x : Space (N + K)}
    (room : x ∈ (read.stored 0).core.realDomain) (old : p.AtPoint x) :
    (afterStore H p valid read positive).AtPoint x := by
  refine ⟨room, old.original, old.map, ?_, ?_⟩
  · intro j
    exact (read.storedMap.current_scale x room (p.node j)).trans (old.scale j)
  · intro j
    exact (read.stored_old_value (p.slot j) room).trans (old.value j)

/-- At the literal storage recut the real product and the exact clock
comparison persist on a smaller fixed ordinary ball.
Source: `04-calculus.tex:223–241,1121–1135`; `05-elimination.tex:233–269,715–729`. -/
theorem afterStore_sameStage_of_slots {s : ℕ → ℕ} {before after : Fin (X.d + 1) → Prop}
    (same : p.SameStage s before) (selected : ∀ i, after i) :
    (afterStore H p valid read positive).SameStage (s ∘ read.storedMap.subsequence) after := by
  let D := (H.absorb f valid read positive).endpoint
  refine ⟨same.strict.comp read.storedMap.strictMono, ?_, ?_, ?_, selected⟩
  · filter_upwards [read.storedMap.strictMono.tendsto_atTop.eventually same.anchors] with a ha
    change p.project (read.storedMap.anchors.point a) = X.anchors.point (s (read.storedMap.subsequence a))
    have hit : read.storedMap.anchors.point a = B.point (read.storedMap.subsequence a) :=
      read.storedMap.exact_hit a
    rwa [hit]
  · exact read.storedMap.strictMono.tendsto_atTop.eventually same.clock
  · obtain ⟨r, hr, matched⟩ := same.common
    obtain ⟨t, ht, ordinaryRoom⟩ := Metric.mem_nhds_iff.mp
      (D.field.core.ordinaryDomain_open.mem_nhds D.field.core.ordinary_contains)
    refine ⟨min r t, lt_min hr ht, ?_⟩
    filter_upwards [read.storedMap.strictMono.tendsto_atTop.eventually matched] with a room
    obtain ⟨ε, hε, reading⟩ := room
    have freeAnchor := ((D.field.core.real_domain_product _).mp (D.anchors.admissible a)).2
    obtain ⟨η, hη, freeRoom⟩ := Metric.mem_nhds_iff.mp
      (D.field.core.freeDomain_open.mem_nhds freeAnchor)
    refine ⟨min ε η, lt_min hε hη, fun x ord fr => ?_⟩
    have inside : x ∈ (read.stored 0).core.realDomain :=
      (D.field.core.real_domain_product _).mpr
        ⟨ordinaryRoom (mem_ball.mpr (lt_min_iff.mp ord).2), freeRoom (mem_ball.mpr (lt_min_iff.mp fr).2)⟩
    apply afterStore_atPoint H p valid read positive inside
    apply reading x (lt_min_iff.mp ord).1
    have hit : D.anchors.point a = B.point (read.storedMap.subsequence a) := read.storedMap.exact_hit a
    change dist (H.endpoint.field.freeInput x) (H.endpoint.field.freeInput (B.point (read.storedMap.subsequence a))) < ε
    rw [← hit]
    exact (lt_min_iff.mp fr).1

/-- The same-stage match retains its scalar arrays and composes its
exact hit clock with that of the literal storage recut. The matched
ordinary radius can be chosen once on the new product.
Source: `04-calculus.tex:223–241,1121–1135`; `05-elimination.tex:233–269,715–729`. -/
theorem afterStore_sameStage {s : ℕ → ℕ} (same : p.SameStage s) :
    (afterStore H p valid read positive).SameStage (s ∘ read.storedMap.subsequence) := by
  refine afterStore_sameStage_of_slots H p valid read positive same ?_
  intro j
  let old : Fin (d + 1) := p.slot j
  have stored := read.stored_old_tree old
  have retained := same.arrays j
  constructor
  · intro sign ν
    exact (congrArg (fun tree => (tree.array sign).coeff (raiseExponent p.node ν)) stored).trans
      (retained.1 sign ν)
  · intro sign ν outside
    exact (congrArg (fun tree => (tree.array sign).coeff ν) stored).trans
      (retained.2 sign ν outside)

#print axioms afterStore_sameStage

end Hilbert16.CleanRoom.ScheduledPreparedRetention
