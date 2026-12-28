import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthGraph
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Both substitutions of the independent transverse argument -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m₀ n₀ k₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The two ordinary factors multiplying the current strict
monomial in the thickness and promotion equations.
Source: `05-elimination.tex:103–135,233–245,345–372`. -/
inductive ScheduledRatio {n : ℕ} : (Space n → ℝ) → Prop
  | thickness (c : ℝ) (j : Fin n) : ScheduledRatio (fun t => c + t j)
  | promotion (sign c : ℝ) (v : Space n) :
      ScheduledRatio (fun t => sign * Real.exp (-(c + ∑ j, v j * t j)))

theorem ScheduledRatio.continuous {n : ℕ} {r : Space n → ℝ} (h : ScheduledRatio r) : Continuous r := by
  cases h <;> fun_prop

/-- An actual selected graph of the width equation, including the
unsolved position used in estimates on the new inputs.
Source: `05-elimination.tex:233–245,264–281,345–372`. -/
structure ScheduledRatioGraph (D : ScheduledPreparedEndpoint source)
    (w : Fin (D.d + 1)) (ν : FlagExponent D.m) (r : Space D.n → ℝ) where
  result : ScheduledPreparedEndpoint source
  chart : AnchoredPacketMap D.field D.anchors result.field
  anchors : result.anchors = chart.anchors
  graph : result.GraphRecipe
  initial : result.chain.initial = D.chain.initial
  index : result.chain.index = D.chain.index ∘ chart.subsequence
  hit : D.chain.Through → result.chain.Through
  fixed : D.chain.FixedFreeAlong id → result.chain.FixedFreeAlong id
  uncut : D.NoCut → result.NoCut
  size : result.n + 1 = D.n
  count : result.k = D.k
  scale : result.m = D.m
  node : ∀ i, (chart.oldNode i).val = i.val
  free : ∀ i, (chart.oldFree i).val = i.val
  ordinary : ∀ x (i : Fin result.n) (j : Fin D.n), i.val = j.val →
    chart.map x (Fin.castAdd D.k j) = x (Fin.castAdd result.k i)
  slot : Fin (D.d + 1) ↪o Fin (result.d + 1)
  name : ∀ i, (slot i).val = i.val
  root : ∀ x ∈ result.field.core.realDomain, result.chain.rootMap.map x = D.chain.rootMap.map (chart.map x)
  reads : ∀ i, ∀ x ∈ result.field.core.realDomain,
    (result.slots (slot i)).value x = (D.slots i).value (chart.map x)
  position : ∃ i, (⟨D, i, chart.map, chart.subsequence, chart.strictMono⟩ :
    ScheduledPreparedPosition source (result.n + result.k)) ∈ result.path
  plain : PlainExtension D result chart.map chart.subsequence chart.strictMono
  equation : ∀ x ∈ result.field.core.realDomain,
    (D.slots w).value (chart.map x) = r (packetOrdinaryInput (chart.map x)) * D.field.monomial ν (chart.map x)

variable {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ}

theorem ScheduledTransverse.solve_ratio (transverse : ScheduledTransverse D w)
    (laws : ScheduledPreparedRouteLaws source) (recipe : D.GraphRecipe) (strict : 0 < ν)
    (form : ScheduledRatio r) (calibrated : ∀ a, (D.slots w).value (D.anchors.point a) =
      r (packetOrdinaryInput (D.anchors.point a)) * D.field.monomial ν (D.anchors.point a)) :
    Nonempty (ScheduledRatioGraph D w ν r) := by
  cases form with
  | thickness c j =>
    obtain ⟨G⟩ := transverse.solve_thickness laws recipe ν strict c j calibrated
    exact ⟨⟨G.result, G.chart, G.anchors, G.graph, G.initial, G.index, G.hit, G.fixed, G.uncut,
      G.size, G.count, G.scale, G.node, G.free, G.ordinary, G.slot, G.name, G.root, G.reads,
      G.position, G.plain, G.equation⟩⟩
  | promotion sign c v =>
    obtain ⟨G⟩ := transverse.solve laws recipe ν strict sign c v (fun a =>
      (calibrated a).trans (by ring))
    refine ⟨⟨G.result, G.chart, G.anchors, G.graph, G.initial, G.index, G.hit, G.fixed, G.uncut,
      G.size, G.count, G.scale, G.node, G.free, G.ordinary, G.slot, G.name, G.root, G.reads,
      G.position, G.plain, fun x hx => (G.equation x hx).trans ?_⟩⟩
    ring

theorem ScheduledRatioGraph.inputs (G : ScheduledRatioGraph D w ν r) (uncut : D.NoCut) :
    Tendsto G.chart.map G.result.sourceFilter D.sourceFilter := by
  obtain ⟨i, mem⟩ := G.position
  have maps : G.result.SendsBalls D G.chart.map G.chart.subsequence :=
    G.result.chain.suffix_balls (G.uncut uncut)
      ⟨D, i, G.chart.map, G.chart.subsequence, G.chart.strictMono⟩ mem
  exact maps.tendsto_source G.chart.strictMono

#print axioms ScheduledRatio.continuous
#print axioms ScheduledTransverse.solve_ratio
#print axioms ScheduledRatioGraph.inputs

end Hilbert16.CleanRoom.Route
