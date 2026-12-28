import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFixedFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFlagRebase
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedRootStart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebaseClock
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedGerms
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRebasedRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # Retesting at a saturation chosen from the current chart -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.OneRateLayers Hilbert16.Retest
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The actual initial test over the original primitive, together with
its newly inserted rows as functions of the added block.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:233–239`. -/
def ScheduledRebasedStart {a d e : ℕ} {G : FlagSignature a d} {O : OrdinaryFlag G e}
    (S : FlagSaturation O) (D : ScheduledPreparedEndpoint source) : Prop :=
  ∃ (U : FlagSaturation (packetOrdinaryFlag P.core A)) (g : Fin k ↪o Fin U.freeCount)
    (C : RealFlagCoordinates F n b) (flag : T = FlagLift F) (expr : Joint.Presented T C)
    (test : Joint.PreparedTested (P := P) (A := A) flag expr U g)
    (legal : FloorPlan.eligible U g)
    (served : ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core)),
    D.chain.initial = scheduledRetestedStart test legal served ∧ ScheduledRebasedRows S U

/-- An eligible extension over the current samples has been tested
on an earlier chart and the finite recipe has been replayed there.
The selected new independent inputs still come from the current
extension. Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269`. -/
structure ScheduledCurrentChart (E : ScheduledPreparedEndpoint source)
    (S : FlagSaturation (packetOrdinaryFlag E.field.core E.anchors))
    (f : Fin E.k ↪o Fin S.freeCount) where
  result : ScheduledPreparedEndpoint source
  paired : ScheduledPreparedRetention E result
  selected : ℕ → ℕ
  strict : StrictMono selected
  graph : result.GraphRecipe
  fixed : E.chain.FixedFreeAlong S.subsequence → result.chain.FixedFreeAlong id
  history : paired.Chronological (S.subsequence ∘ selected) (fun _ _ h => h.LeadingComparison)
  samples : paired.ExactSamples (S.subsequence ∘ selected)
  nodes : HEq paired.node S.oldNode
  frees : HEq paired.free f
  size : result.n = S.ordinaryCount
  start : ScheduledRebasedStart S result
  addedOrdinary : ∀ a (i : Fin result.n) (j : Fin S.ordinaryCount), i.val = j.val →
    i.val < S.ordinaryCount - E.n →
      result.anchors.point a (Fin.castAdd result.k i) = S.flag.ordinary (selected a) j
  addedFree : ∀ a (i : Fin result.k) (j : Fin S.freeCount), i.val = j.val → i ∉ range paired.free →
    result.anchors.point a (Fin.natAdd result.n i) =
      S.flag.sequence.scale (selected a) (S.signature.freeNode j)

variable {E D : ScheduledPreparedEndpoint source}
  {S : FlagSaturation (packetOrdinaryFlag E.field.core E.anchors)} {f : Fin E.k ↪o Fin S.freeCount}
  {l : ℕ} {earlier : OrdinaryFlag E.F l} {clock : ℕ → ℕ}

private theorem fresh_free {a b d : ℕ} (size : a = b)
    {g : Fin d ↪o Fin a} {h : Fin d ↪o Fin b} (same : HEq g h)
    {i : Fin a} {j : Fin b} (eq : i.val = j.val) (fresh : i ∉ range g) :
    j ∉ range h := by
  subst a
  rw [← eq_of_heq same, ← Fin.ext eq]
  exact fresh

theorem ScheduledRebasedStart.signature (h : ScheduledRebasedStart S D) :
    D.m = S.scaleCount ∧ D.k = S.freeCount ∧ HEq D.F S.signature := by
  obtain ⟨U, g, C, flag, expr, test, legal, served, start, rows⟩ := h
  have sig := D.chain.initial_signature
  rw [start] at sig
  exact ⟨sig.1.symm.trans rows.scales, sig.2.1.symm.trans rows.frees,
    sig.2.2.1.symm.trans rows.signature⟩

/-- Compose the selections of the earlier test and the replayed
calculation. This retains even an ordinary remainder that happens
to vanish at all samples. -/
theorem ScheduledFlagRebase.current_chart (R : ScheduledFlagRebase S f earlier clock)
    (p : ScheduledPreparedRetention E D) (s : ℕ → ℕ) (hs : StrictMono s)
    (size : D.n = R.test.ordinaryCount - l + E.n) (graph : D.GraphRecipe)
    (fixed : E.chain.FixedFreeAlong (S.subsequence ∘ R.selected) → D.chain.FixedFreeAlong id)
    (whole : p.Chronological ((S.subsequence ∘ R.selected) ∘ s) (fun _ _ h => h.LeadingComparison))
    (samples : p.ExactSamples ((S.subsequence ∘ R.selected) ∘ s))
    (nodes : HEq p.node R.test.oldNode) (frees : HEq p.free R.free)
    (start : ScheduledRebasedStart S D)
    (ord : ∀ a (i : Fin D.n) (j : Fin R.test.ordinaryCount), i.val = j.val →
      i.val < R.test.ordinaryCount - l →
        D.anchors.point a (Fin.castAdd D.k i) = R.test.flag.ordinary (s a) j)
    (free : ∀ a (i : Fin D.k) (j : Fin R.test.freeCount), i.val = j.val → i ∉ range p.free →
      D.anchors.point a (Fin.natAdd D.n i) =
        R.test.flag.sequence.scale (s a) (R.test.signature.freeNode j)) :
    Nonempty (ScheduledCurrentChart E S f) := by
  have shape := R.size
  have more : E.n ≤ S.ordinaryCount := by
    simpa using Fintype.card_le_of_injective S.retainedOrdinary S.retainedOrdinary.injective
  have width : D.n = S.ordinaryCount := by omega
  have inputs := frees.trans R.inputs
  refine ⟨⟨D, p, R.selected ∘ s, R.strict.comp hs, graph,
    fun old => fixed (E.chain.fixedFreeAlong_comp (v := S.subsequence) (t := R.selected) old R.strict),
    whole, samples, nodes.trans R.nodes, inputs, width, start, ?_, ?_⟩⟩
  · intro a i j eq fresh
    let x : Fin R.test.ordinaryCount := ⟨i.val, by omega⟩
    exact (ord a i x rfl (by omega)).trans (R.insertedOrdinary (s a) x j eq fresh)
  · intro a i j eq fresh
    let x : Fin R.test.freeCount := Fin.cast R.frees.symm j
    have unused : j ∉ range f := fresh_free start.signature.2.1 inputs eq fresh
    exact (free a i x eq fresh).trans (R.insertedFree (s a) x j rfl unused)

#print axioms ScheduledRebasedStart.signature
#print axioms ScheduledFlagRebase.current_chart

end Hilbert16.CleanRoom.Route
