import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestOrigin
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFiniteRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledLeadingPassiveRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAt
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestReselection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSelectedCopy
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinementBase
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Retesting regular graphs on a prescribed eligible flag -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m n k d l : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {recipe : RootCertificate.Recipe P A} (records : ScheduledRootRecords recipe)
  (uniform : UniformRootLaws P.core) (positive : P.Positive)
  (recorded : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core))
  {c : Space l} {Y : Fin (d + 1) → RealPacketField Tag F l c}
  {B : PacketRegimeWitness (Y 0).core}

/-- Retest a finite calculation of regular graphs, affine changes,
positive stores and ordinary corrections. All new passive and free
values come from the prescribed saturation at the same indices as
the retained hits. Each matched position retains its leading germs.
Source: `04-calculus.tex:1107–1137`, `05-elimination.tex:233–269,387–400`. -/
theorem ScheduledRootRecords.retest_graph_recipe
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform))
    (H : ScheduledPreparedChain (recipe.certificate uniform)
      (OrderIso.refl (Fin k)).toOrderEmbedding Y B)
    (start : H.initial = (records.start uniform positive recorded).endpoint)
    (graph : H.endpoint.GraphRecipe)
    (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount)
    (eligible : FloorPlan.eligible S free) {v : ℕ → ℕ} (hv : StrictMono v)
    (onClock : S.subsequence = H.index ∘ v) :
    ∃ (D : ScheduledPreparedEndpoint (recipe.certificate uniform))
      (p : ScheduledPreparedRetention H.endpoint D) (s : ℕ → ℕ),
      StrictMono s ∧ D.n = S.ordinaryCount - n + l ∧ D.GraphRecipe ∧ D.chain.FixedFreeAlong id ∧
      p.Chronological (v ∘ s) (fun _ _ h => h.LeadingComparison) ∧
      p.ExactSamples (v ∘ s) ∧ (H.Through → D.chain.Through) ∧
      HEq p.node S.oldNode ∧ HEq p.free free ∧
      (∃ (test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression S free)
        (legal : FloorPlan.eligible S free)
        (served : ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core)),
        D.chain.initial = (ScheduledPreparedChain.startRetested (source := recipe.certificate uniform)
          (.ofTest legal test) served).endpoint) ∧
      (∀ a (i : Fin D.n) (j : Fin S.ordinaryCount), i.val = j.val → i.val < S.ordinaryCount - n →
        D.anchors.point a (Fin.castAdd D.k i) = S.flag.ordinary (s a) j) ∧
      ∀ a (i : Fin D.k) (j : Fin S.freeCount), i.val = j.val → i ∉ range p.free →
        D.anchors.point a (Fin.natAdd D.n i) = S.flag.sequence.scale (s a) (S.signature.freeNode j) := by
  obtain ⟨test, served, paired, _⟩ :=
    records.retainedStart uniform positive recorded S free eligible
  let J := (ScheduledPreparedChain.startRetested (source := recipe.certificate uniform)
    (.ofTest eligible test) served).endpoint
  let u (a : ℕ) := a + test.offset
  have hu : StrictMono u := fun _ _ h => Nat.add_lt_add_right h _
  have tick (a : ℕ) : J.chain.index (id a) = H.index ((v ∘ u) a) := congrFun onClock (u a)
  have initial : ∃ g : ScheduledPreparedRetention H.initial J,
      g.Chronological test.anchorMap.subsequence ∧
      J.n - H.initial.n = S.ordinaryCount - n ∧ HEq g.node S.oldNode ∧ HEq g.free free := by
    rw [start]
    exact ⟨scheduledSelectedRootRetention records uniform positive recorded S free eligible test served,
      paired, rfl, HEq.rfl, HEq.rfl⟩
  obtain ⟨g, first, dim, nodes, frees⟩ := initial
  obtain ⟨D, p, w, hw, ins, whole, _, keep⟩ :=
    H.retest_original_free laws graph.covered (fun i => ⟨i, rfl⟩) g first strictMono_id (hv.comp hu) tick
  have size : D.n - l = S.ordinaryCount - n := ins.2.2.2.symm.trans dim
  have le : l ≤ D.n := by
    let embedding : Fin l ↪ Fin D.n := p.ordinary
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding embedding
  obtain ⟨N, C, U, chart, points, _, init, fixFree, paired', exactSamples⟩ :=
    p.reselect_exact whole ScheduledPreparedRetention.stable_leading
  let t (a : ℕ) := a + N
  have ht : StrictMono t := fun _ _ h => Nat.add_lt_add_right h _
  have dimension : D.n = S.ordinaryCount - n + l := by omega
  refine ⟨U.endpoint, p.selectedCopy U chart, u ∘ w ∘ t, hu.comp (hw.comp ht), dimension,
    paired'.graphRecipe graph, fixFree id (keep.1.2 t True.intro (H.fixedFreeAlong_of_surjective (fun i => ⟨i, rfl⟩) _)),
    paired', exactSamples, exactSamples.through,
    ins.1.symm.trans nodes, ins.2.1.symm.trans frees,
    ⟨test, eligible, served, init.trans keep.1.1⟩, ?_, ?_⟩
  · intro a i j eq fresh
    have read := (keep.2 (t a)).2.1 i j eq (show i.val < D.n - l by rw [size]; exact fresh)
    change C.point a (Fin.castAdd D.k i) = _
    rw [points]
    refine read.trans ?_
    change test.regime.point (w (t a)) (Fin.castAdd S.freeCount j) = _
    rw [test.point_eq]
    exact Fin.append_left _ _ _
  · intro a i j eq fresh
    have read := (keep.2 (t a)).2.2 i j eq fresh
    change C.point a (Fin.natAdd D.n i) = _
    rw [points]
    refine read.trans ?_
    change test.regime.point (w (t a)) (Fin.natAdd S.ordinaryCount j) = _
    rw [test.point_eq]
    exact Fin.append_right _ _ _

#print axioms ScheduledRootRecords.retest_graph_recipe

end Hilbert16.CleanRoom.Route
