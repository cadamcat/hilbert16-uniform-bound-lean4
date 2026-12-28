import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledComparisonRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Root
/-! # Retaining a transverse position through successive insertions -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  (q : ScheduledPreparedRetention D J)

/-- The old rows remain independent of nodes added by either
extension. Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269`. -/
def comp : ScheduledPreparedRetention E J where
  node := p.node.trans q.node
  free := p.free.trans q.free
  ordinary := p.ordinary.trans q.ordinary
  slot := p.slot.trans q.slot
  zero := (congrArg q.slot p.zero).trans q.zero
  base i := (q.base (p.ordinary i)).trans (p.base i)
  original i := (congrArg q.node (p.original i)).trans (q.original i)
  originalFree i := (congrArg q.free (p.originalFree i)).trans (q.originalFree i)
  freeNode i := (congrArg q.node (p.freeNode i)).trans (q.freeNode _)
  dependent i h := q.dependent _ (p.dependent i h)
  coefficients i h j := (q.coefficients _ (p.dependent i h) _).trans (p.coefficients i h j)
  unused i h j outside := by
    by_cases kept : j ∈ range q.node
    · obtain ⟨l, rfl⟩ := kept
      exact (q.coefficients _ (p.dependent i h) _).trans (p.unused i h l
        (fun ⟨a, ha⟩ => outside ⟨a, congrArg q.node ha⟩))
    · exact q.unused _ (p.dependent i h) j kept

theorem comp_passive (first : p.Passive) (second : q.Passive) : (p.comp q).Passive := by
  constructor
  · intro j
    have le : E.n ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
    have le' : D.n ≤ J.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding q.ordinary
    change (q.ordinary (p.ordinary j)).val = _
    rw [second.1, first.1]
    omega
  · intro i outside
    by_cases h : i ∈ range q.ordinary
    · obtain ⟨j, rfl⟩ := h
      rw [q.base]
      exact first.2 j fun ⟨l, h⟩ => outside ⟨l, congrArg q.ordinary h⟩
    · exact second.2 i h

theorem comp_project (x : Space (J.n + J.k)) :
    (p.comp q).project x = p.project (q.project x) := by
  funext i
  induction i using Fin.addCases <;> simp only [project, Fin.append_left, Fin.append_right] <;> rfl

theorem comp_at {x : Space (J.n + J.k)} (outer : p.AtPoint (q.project x)) (inner : q.AtPoint x) :
    (p.comp q).AtPoint x := by
  refine ⟨inner.target, ?_, ?_, ?_, ?_⟩
  · rw [p.comp_project]
    exact outer.original
  · rw [p.comp_project]
    exact inner.map.trans outer.map
  · intro i
    rw [p.comp_project]
    exact (inner.scale (p.node i)).trans (outer.scale i)
  · intro i
    rw [p.comp_project]
    exact (inner.value (p.slot i)).trans (outer.value i)

theorem project_source {s : ℕ → ℕ} {compare : Fin (D.d + 1) → Prop} (same : q.SameStage s compare) :
    Tendsto q.project J.sourceFilter D.sourceFilter := by
  apply tendsto_def.mpr
  intro t ht
  obtain ⟨r, hr, room⟩ := (D.source_eventually (test := fun z => z ∈ t)).mp ht
  refine (J.source_eventually (test := fun z => q.project z ∈ t)).mpr ⟨r, hr, ?_⟩
  filter_upwards [same.anchors, same.strict.tendsto_atTop.eventually room] with a on allowed x hx
  apply allowed
  refine ⟨mem_ball.mpr ?_, fun i => ?_⟩
  · rw [← on]
    exact (q.project_dist x _).trans_lt (mem_ball.mp hx.1)
  · rw [← on]
    simp only [project, Fin.append_right, q.originalFree]
    exact hx.2 i

/-- Composition keeps the identities as germs in all the independent
directions before differentiation. -/
theorem comp_readings {s : ℕ → ℕ} {compare : Fin (D.d + 1) → Prop} (same : q.SameStage s compare)
    (uncut : D.NoCut) (refined : J.NoCut)
    (old : ∀ᶠ x in D.sourceFilter, ∀ᶠ y in 𝓝 x, p.AtPoint y) :
    ∀ᶠ x in J.sourceFilter, ∀ᶠ y in 𝓝 x, (p.comp q).AtPoint y := by
  filter_upwards [(q.project_source same).eventually old, q.source_readings same uncut refined] with x h g
  filter_upwards [(q.project_analytic x).continuousAt.tendsto.eventually h, g] with y a b
  exact p.comp_at q a b

#print axioms comp_passive
#print axioms comp_project
#print axioms comp_at
#print axioms project_source
#print axioms comp_readings

end Hilbert16.CleanRoom.ScheduledPreparedRetention
