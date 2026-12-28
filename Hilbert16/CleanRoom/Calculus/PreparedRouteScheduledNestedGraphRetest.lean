import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteBalancedFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteFlagComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteNarrow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFiniteRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestReselection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Origin
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Retesting regular graphs after a previous insertion -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedChain

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open ScheduledPreparedRetention

variable {T Tag : Type} {m₀ k₀ n₀ m k n d : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {F : FlagSignature m k} {b : Space n} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F n b} {B : PacketRegimeWitness (Y 0).core}

/-- The selected samples of the final chart come from a strict
subsequence of its own initial test, including the test offset.
Source: `04-calculus.tex:1121–1137`, `05-elimination.tex:254–269`. -/
theorem index_through_initial (H : ScheduledPreparedChain source free Y B) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ H.index = H.initial.chain.index ∘ t := by
  induction H with
  | start | startRetested => exact ⟨id, strictMono_id, rfl⟩
  | absorb _ _ _ read _ ih =>
    obtain ⟨t, strict, eq⟩ := ih
    exact ⟨t ∘ read.storedMap.subsequence, strict.comp read.storedMap.strictMono,
      congrArg (· ∘ read.storedMap.subsequence) eq⟩
  | move _ _ step ih =>
    obtain ⟨t, strict, eq⟩ := ih
    exact ⟨t ∘ step.clock, strict.comp step.strict, congrArg (· ∘ step.clock) eq⟩
  | narrow _ _ _ _ _ ih => exact ih
  | implicit _ _ _ _ step ih =>
    obtain ⟨t, strict, eq⟩ := ih
    exact ⟨t ∘ step.clock, strict.comp step.strict, congrArg (· ∘ step.clock) eq⟩
  | adjust _ _ _ _ _ ih => exact ih
  | subsequence _ s hs ih =>
    obtain ⟨t, strict, eq⟩ := ih
    exact ⟨t ∘ s, strict.comp hs, congrArg (· ∘ s) eq⟩

#print axioms index_through_initial

end Hilbert16.CleanRoom.ScheduledPreparedChain

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)
  {S : FlagSaturation (packetOrdinaryFlag P.core A)}
  {u₀ : Fin k ↪o Fin S.freeCount} {D : FlagSaturation S.flag}
  {v₀ : Fin S.freeCount ↪o Fin D.freeCount}
  {C₀ : RealFlagCoordinates F n b} {flag : T = FlagLift F} {e : Joint.Presented T C₀}
  (old : Joint.PreparedTested (P := P) (A := A) flag e S u₀)
  (oldEligible : FloorPlan.eligible S u₀)
  (prior : ScheduledPreparedRecorded old.field.core (fun _ : Fin 1 => old.field.core))
  {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag S.signature l c}
  {B : PacketRegimeWitness (Y 0).core}

include records positive in
/-- Retest a calculation that started with a previous eligible insertion.
New parameters and the previous hits use a common subsequence of the
relative refinement. The original free inputs stay fixed. Without explicit product
cuts the previously inserted free inputs can also be corrected.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,387–400`. -/
theorem ScheduledRootRecords.retest_nested_graph_recipe
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    (H : ScheduledPreparedChain (recipe.certificate uniform) u₀ Y B)
    (start : H.initial = scheduledRetestedStart old oldEligible prior)
    (graph : H.endpoint.GraphRecipe)
    (eligible : FloorPlan.eligible D v₀) (retained : PreparedRetainedFlagChart D)
    {v : ℕ → ℕ} (hv : StrictMono v) (onClock : S.subsequence ∘ D.subsequence = H.index ∘ v)
    (tail : ∀ a, old.offset ≤ D.subsequence a) (control : H.FixedFreeAlong v ∨ H.endpoint.NoCut) :
    ∃ (W : ScheduledPreparedEndpoint (recipe.certificate uniform))
      (p : ScheduledPreparedRetention H.endpoint W) (s : ℕ → ℕ),
      StrictMono s ∧ W.n = D.ordinaryCount - S.ordinaryCount + l ∧ W.GraphRecipe ∧
      (H.FixedFreeAlong v → W.chain.FixedFreeAlong id) ∧
      p.Chronological (v ∘ s) (fun _ _ h => h.LeadingComparison) ∧
      p.ExactSamples (v ∘ s) ∧ (H.Through → W.chain.Through) ∧
      HEq p.node D.oldNode ∧ HEq p.free v₀ ∧
      (∃ (test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression (prepared_compose_saturation S D) (u₀.trans v₀))
        (legal : FloorPlan.eligible (prepared_compose_saturation S D) (u₀.trans v₀))
        (served : ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core)),
        W.chain.initial = (ScheduledPreparedChain.startRetested (source := recipe.certificate uniform)
          (.ofTest legal test) served).endpoint) ∧
      (∀ a (i : Fin W.n) (j : Fin D.ordinaryCount), i.val = j.val → i.val < D.ordinaryCount - S.ordinaryCount →
        W.anchors.point a (Fin.castAdd W.k i) = D.flag.ordinary (s a) j) ∧
      ∀ a (i : Fin W.k) (j : Fin D.freeCount), i.val = j.val → i ∉ range p.free →
        W.anchors.point a (Fin.natAdd W.n i) = D.flag.sequence.scale (s a) (D.signature.freeNode j) := by
  have legal := prepared_compose_eligible S D oldEligible eligible retained
  obtain ⟨test, served⟩ :=
    records.retested (prepared_compose_saturation S D) (u₀.trans v₀) positive legal
  let J := scheduledRetestedStart (source := recipe.certificate uniform) test legal served
  let u (a : ℕ) := a + test.offset
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_right h _
  have tick (a : ℕ) : J.chain.index (id a) = H.index ((v ∘ u) a) := congrFun onClock (u a)
  have initial : ∃ g : ScheduledPreparedRetention H.initial J,
      g.Chronological (fun a => D.subsequence (a + test.offset) - old.offset) ∧
      J.n - H.initial.n = D.ordinaryCount - S.ordinaryCount ∧ HEq g.node D.oldNode ∧ HEq g.free v₀ := by
    rw [start]
    exact ⟨scheduled_nested_root_retention old test oldEligible eligible legal prior served,
      scheduled_nested_root_chronological old test oldEligible eligible legal prior served retained
        (fun a => tail (a + test.offset)), rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨g, first, dim, nodes, frees⟩ := initial
  obtain ⟨W, p, w, hw, ins, allSteps, _, keep⟩ :=
    H.replay_controlled laws graph.covered (hv.comp hu)
      (control.imp_left (fun fixed => H.fixedFreeAlong_comp fixed hu)) g first strictMono_id tick
  have whole := allSteps.leading laws.formation
  have size : W.n - l = D.ordinaryCount - S.ordinaryCount := ins.2.2.2.symm.trans dim
  have le : l ≤ W.n := by
    let embedding : Fin l ↪ Fin W.n := p.ordinary
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding embedding
  obtain ⟨N, C, U, chart, points, _, init, fixFree, paired', exactSamples⟩ :=
    p.reselect_exact whole ScheduledPreparedRetention.stable_leading
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have dimension : W.n = D.ordinaryCount - S.ordinaryCount + l := by omega
  refine ⟨U.endpoint, p.selectedCopy U chart, u ∘ w ∘ t, hu.comp (hw.comp ht), dimension,
    paired'.graphRecipe graph, fun fixed => fixFree id (keep.1.2 t True.intro
      (H.fixedFreeAlong_comp (v := v) (t := u ∘ w ∘ t) fixed (hu.comp (hw.comp ht)))),
    paired', exactSamples, exactSamples.through,
    ins.1.symm.trans nodes, ins.2.1.symm.trans frees,
    ⟨test, legal, served, init.trans keep.1.1⟩, ?_, ?_⟩
  · intro a i j eq fresh
    have read := (keep.2 (t a)).2.1 i j eq (show i.val < W.n - l by rw [size]; exact fresh)
    change C.point a (Fin.castAdd W.k i) = _
    rw [points]
    refine read.trans ?_
    change test.regime.point (w (t a)) (Fin.castAdd D.freeCount j) = _
    rw [test.point_eq]
    exact Fin.append_left _ _ _
  · intro a i j eq fresh
    have read := (keep.2 (t a)).2.2 i j eq fresh
    change C.point a (Fin.natAdd W.n i) = _
    rw [points]
    refine read.trans ?_
    change test.regime.point (w (t a)) (Fin.natAdd D.ordinaryCount j) = _
    rw [test.point_eq]
    exact Fin.append_right _ _ _

#print axioms ScheduledRootRecords.retest_nested_graph_recipe

end Hilbert16.CleanRoom.Route
