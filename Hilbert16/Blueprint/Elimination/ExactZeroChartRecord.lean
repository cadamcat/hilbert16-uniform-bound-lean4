import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
/-!
# The exact-mode output record of simultaneous elimination

The record `ExactZeroChart` and its two consequences `anchors_zero` and
`free_variation`, in a module that imports only the packet-chart and
retestable-field layers. `ExactZeroCharts` re-exports them unchanged.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

/-- The exact-mode output of simultaneous elimination. The final chart
retains actual values, original domains, every old free coordinate and all
current old scales. Its selected reference is the actual hit sequence.
Retestability concerns this constructed field, including all prior regular
changes and ordinary restrictions. Source: `05-elimination.tex:618–626,
687–705,710–890,1017–1051,1098–1125`. -/
structure ExactZeroChart {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) where
  Tag : Type
  scaleCount : ℕ
  freeCount : ℕ
  ordinaryCount : ℕ
  signature : FlagSignature scaleCount freeCount
  point : Space ordinaryCount
  field : RealPacketField Tag signature ordinaryCount point
  positive : field.Positive
  chart : AnchoredPacketMap P A field
  ordinary_le : ordinaryCount ≤ n
  zero_data : field.core.tree.array.IsZero

/-- Actual zero hits survive the exact chart map and its subsequence. -/
theorem ExactZeroChart.anchors_zero {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    {A : PacketRegimeWitness P.core} (E : ExactZeroChart P A)
    (hzero : ∀ q, P.value (A.point q) = 0) :
    ∀ q, E.field.value (E.chart.anchors.point q) = 0 := by
  intro q
  rw [E.chart.actual_pullback _ (E.chart.anchors.admissible q), E.chart.exact_hit]
  exact hzero (E.chart.subsequence q)

/-- Pull back an arbitrary proposed isolation neighborhood to the exact
chart. Its explicit old-free recovery returns a distinct original zero.
Source: `05-elimination.tex:1106–1135`. -/
theorem ExactZeroChart.free_variation {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    {A : PacketRegimeWitness P.core} (E : ExactZeroChart P A)
    (hvariation : PacketFreeVariation E.field E.chart.anchors) : PacketFreeVariation P A := by
  intro j
  obtain ⟨q, hq⟩ := hvariation (E.chart.oldFree j)
  refine ⟨E.chart.subsequence q, ?_⟩
  intro U hU hanchor
  have ha := E.chart.anchors.admissible q
  have hc : ContinuousAt E.chart.map (E.chart.anchors.point q) :=
    (E.chart.analytic.continuousOn _ ha).continuousAt (E.field.core.realDomain_open.mem_nhds ha)
  have hnear : {x | E.chart.map x ∈ U} ∈ 𝓝 (E.chart.anchors.point q) :=
    hc.eventually (hU.mem_nhds (by rw [E.chart.exact_hit]; exact hanchor))
  obtain ⟨V, hV, hVopen, hanchorV⟩ := mem_nhds_iff.mp hnear
  obtain ⟨x, hxV, hx, hxzero, hdifferent⟩ := hq V hVopen hanchorV
  refine ⟨E.chart.map x, hV hxV, E.chart.admissible x hx,
    (E.chart.actual_pullback x hx).symm.trans hxzero, ?_⟩
  rw [← E.chart.exact_hit q, E.chart.free_input x hx j,
    E.chart.free_input (E.chart.anchors.point q) ha j]
  exact hdifferent

end Hilbert16.Blueprint.Elimination
