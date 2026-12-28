import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.ExistsTrackingPerturbationInNeighborhoods
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.ValueZeroOfActualValueZero
import Hilbert16.Blueprint.Elimination.Normalization.ExistsTailTargets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.Clearing.ClearedAnalyticGraphSystem
import Hilbert16.Blueprint.Matching.ExpressionRegularity
import Hilbert16.Blueprint.Matching.FreeRecovery
import Hilbert16.Blueprint.Matching.JetLifts.BoundedGeneratorJetLift
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.SeparationResults
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValuesProof
import Hilbert16.CleanRoom.Calculus.PreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.Calculus.ZeroTargets
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ExactChartPullback
import Hilbert16.DifferentialClearing.Clearing
import Hilbert16.GeneratorJets.LimitGraph
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativePreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PreparedNativeRecipeCertificate
import Hilbert16.TerminalAtlas.RootAdapter.Pending.PreparedTerminalRegime
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSelection
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSourceSelection
/-! # The prepared calculus obligations for terminal sequential resolution -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.TerminalAtlas Hilbert16.OneRateLayers
open Hilbert16.TerminalAtlas.RootAdapter Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.CleanRoom Hilbert16.CleanRoom.Route Hilbert16.CleanRoom.Refinement
open scoped Topology

/-- The selected prepared scalar with its tested recipe and the exact
tail of the original anchors. Source: `04-calculus.tex:185–241,1107–1137`. -/
structure PreparedNativeRootOn {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core) where
  field : RealPacketField (FlagLift F) F n b
  anchors : PacketRegimeWitness field.core
  recipe : RootCertificate.Recipe field anchors
  uniform : UniformRootLaws field.core
  eligible : recipe.PreparedEligible
  positive : field.Positive
  recorded : JointGrowth.Recorded field.core (fun _ : Fin 1 => field.core)
  prepared : JointGrowth.ReserveDraft.PreparedRecorded field.core (fun _ : Fin 1 => field.core)
  room : field.core.realDomain ⊆ P.core.realDomain
  value : EqOn field.value P.value field.core.realDomain
  scale : ∀ x ∈ field.core.realDomain, field.scale x = P.scale x
  offset : ℕ
  hit : ∀ q, anchors.point q = A.point (q + offset)

/-- The divergent terminal assembly and the prepared root on its scalar.
Source: `11-counting.tex:838–930`. -/
structure PreparedTerminalStart {a n m extra : ℕ} {S : OpenSystem a n m}
    (G : OpenSystem.Generated S extra) (sequence : ℕ → Space (a + n + extra)) where
  graph : DivergentTerminalGraph G sequence
  raw : ChartFramedRawData graph
  constructed : ChartFramedCommonSystemSource raw
  root : PreparedNativeRootOn constructed.erase.erase.packet.scalar constructed.erase.erase.packet.anchors

/-- Select the prepared start on the actual divergent terminal sequence. -/
noncomputable def preparedTerminalStart {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (zero : ∀ q, sequence q ∈ G.zeros)
    (divergent : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    PreparedTerminalStart G sequence :=
  Classical.choice (by
    obtain ⟨graph, raw, constructed, root⟩ :=
      terminalRegime_hasPreparedNativeStart E G sequence zero divergent
    obtain ⟨X, B, recipe, uniform, tested, positive, record, prepared, room, value, scale, offset, hit⟩ := root
    exact ⟨⟨graph, raw, constructed,
      ⟨X, B, recipe, uniform, tested, positive, record, prepared, room, value, scale, offset, hit⟩⟩⟩)

/-- The selected scalar vanishes at its prepared anchors because they are
a tail of the anchors of the original scalar. -/
theorem PreparedTerminalStart.root_zero {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (start : PreparedTerminalStart G sequence) (zero : ∀ q, sequence q ∈ G.zeros) (q : ℕ) :
    start.root.field.value (start.root.anchors.point q) = 0 := by
  let P := start.constructed.erase.erase.packet
  calc
    start.root.field.value (start.root.anchors.point q) =
      P.scalar.value (start.root.anchors.point q) := start.root.value (start.root.anchors.admissible q)
    _ = P.scalar.value (P.anchors.point (q + start.root.offset)) :=
      congrArg P.scalar.value (start.root.hit q)
    _ = 0 := P.anchors_zero zero _

/-- Exact elimination with retesting at the prepared roots of divergent
terminal sequences, for every record of the reached products which the
calculus selects with the root. Source: `05-elimination.tex:618–625`;
`04-calculus.tex:1107–1137`. -/
def PreparedTerminalExactElimination : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (zero : ∀ q, sequence q ∈ G.zeros)
    (divergent : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)),
    ∀ (start : PreparedTerminalStart G sequence) (records : ScheduledRecords),
      letI := records
      let root := start.root
      (∀ q, root.field.value (root.anchors.point q) = 0) →
      ScheduledRootRecords root.recipe →
      ScheduledPreparedRouteLaws (root.recipe.certificate root.uniform) →
      Nonempty (ExactZeroChart root.field root.anchors)

/-- The packet calculus on the certificates selected in divergent terminal
sequences, with the record of its reached products.
Source: `04-calculus.tex:184–241`. -/
def PreparedTerminalCalculus : Prop :=
  ∀ {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (zero : ∀ q, sequence q ∈ G.zeros)
    (divergent : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)),
    ∃ (start : PreparedTerminalStart G sequence) (records : ScheduledRecords),
      letI := records
      ScheduledRootRecords start.root.recipe ∧
        ScheduledPreparedRouteLaws (start.root.recipe.certificate start.root.uniform)

/-- Actual generator jets and cleared equations give an analytic resolution
on a tail of the selected subsequence. Source: `11-counting.tex:611–702,724–836`. -/
private theorem bounded_terminal_resolution_of_jets
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (corner : BoundedTerminalJetCorner E G sequence) :
    Nonempty (AnalyticZeroGraphResolution G sequence) := by
  obtain ⟨L⟩ := Packages.bounded_terminal_generator_jets_proof E G sequence corner
  obtain ⟨C⟩ := Packages.cleared_finite_differential_closure_proof G G.isOpen_domain L.graph L.limit L.jets
  have hnear : ∀ᶠ q in atTop,
      Fin.append (sequence (L.subsequence q)) (L.graph.branch (sequence (L.subsequence q))) ∈
        C.neighborhood := L.converges.eventually (C.neighborhood_open.mem_nhds C.contains)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hnear
  refine ⟨{
    subsequence := fun q => L.subsequence (q + N)
    strictMono := fun i j hij => L.strictMono (Nat.add_lt_add_right hij N)
    added := L.added
    graph := L.graph
    graph_admissible := fun q => L.graph_admissible (q + N)
    limit := L.limit
    converges := L.converges.comp (tendsto_add_atTop_nat N)
    equationCount := C.equationCount
    equation := C.equation
    analytic := C.analytic
    domain := C.domain
    domain_open := C.domain_open
    retains := C.retains
    zero_germ := ?_
  }⟩
  intro q
  exact ⟨C.neighborhood, C.neighborhood_open, hN (q + N) (by omega), C.zeros⟩

/-- A tracking perturbation keeps the target sequence in the domain of
exact real zero separation. Source: `03-separation.tex:222–227`, `05-elimination.tex:1106–1135`. -/
private theorem zero_field_variation
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (P : RealPacketField Tag F n b) (A : PacketRegimeWitness P.core)
    (zero : P.core.tree.array.IsZero) : PacketFreeVariation P A := by
  intro j
  by_contra absent
  push Not at absent
  choose U opened contains noZero using absent
  obtain ⟨W, near, admissible, different⟩ :=
    P.core.exists_tracking_perturbation_in_neighborhoods A j U opened contains
  obtain ⟨R⟩ := PacketRequest.nonempty m n k b
  obtain ⟨R', _, vanishes⟩ := realZeroSeparation P.data zero R
  obtain ⟨N, T, hit⟩ := PacketRegimeWitness.exists_tail_targets W R'
  obtain ⟨q, hq⟩ := (vanishes T).exists
  have actual := PacketTargets.value_zero_of_actualValue_zero (P := P) T q hq
  rw [hit q] at actual
  exact different (q + N) (noZero (q + N) (W.point (q + N)) (near (q + N)) (admissible (q + N)) actual)

/-- The prepared inputs suffice for the terminal sequential resolution.
Source: `05-elimination.tex:1038–1135`; `11-counting.tex:704–936`. -/
theorem terminal_sequential_resolution_of_route_ledger
    (elimination : PreparedTerminalExactElimination) (calculus : PreparedTerminalCalculus)
    (a n m : ℕ) (S : OpenSystem a n m) (E : TerminalSystem S) :
    TerminalSequentialResolution S := by
  classical
  intro extra G sequence _ zero
  by_cases bounded : Nonempty (BoundedTerminalJetCorner E G sequence)
  · exact Or.inl (bounded_terminal_resolution_of_jets E G sequence bounded.some)
  · obtain ⟨start, records, rooted, laws⟩ := calculus E G sequence zero bounded
    let P := start.constructed.erase.erase.packet
    let root := start.root
    obtain ⟨exactChart⟩ :=
      elimination E G sequence zero bounded start records (start.root_zero zero) rooted laws
    let chart := ExactZeroChart.ofStart root.room root.value root.scale root.offset root.hit exactChart
    have variation := chart.free_variation
      (zero_field_variation chart.field chart.chart.anchors chart.zero_data)
    exact Or.inr (original_nonisolated_of_packet_variation P zero variation)

#check terminal_sequential_resolution_of_route_ledger
#print axioms preparedTerminalStart
#print axioms terminal_sequential_resolution_of_route_ledger

end Hilbert16.FramePolynomial

/-! ## The two inputs

| Proposition | Source | Argument | Proof |
|---|---|---|---|
| `PreparedTerminalExactElimination` | 05:618–625; 04:1107–1137 | Exact elimination and retesting | `preparedTerminalExactElimination_proof` |
| `PreparedTerminalCalculus` | 04:184–241 | Packet calculus on the reached products | `preparedTerminalCalculus_proof` |
-/
