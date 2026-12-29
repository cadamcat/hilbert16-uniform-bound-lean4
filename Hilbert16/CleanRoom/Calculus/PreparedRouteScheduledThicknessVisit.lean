import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessSample
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisitRecords
/-! # Retaining the earlier occurrence after one thickness equation -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}
  {E : ScheduledPreparedEndpoint source} {V : C.VisibleCall} (R : V.Past E)

open Hilbert16.FlagSequences ScheduledComparedLift


namespace Terminal.Visit

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
  {J : Visit I} {w : Fin (J.result.d+1)} {M : ℕ}
  (U : ScheduledThicknessOpening J.result w ((M+1) • D.exponent) 0)

structure Thin {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
    (J : Visit I) {w : Fin (J.result.d+1)} {M : ℕ}
    (U : ScheduledThicknessOpening J.result w ((M+1) • D.exponent) 0) where
  passage : J.past.mark.Insertion U.retest.paired U.added
  ξ : Fin (U.solved.result.n+U.solved.result.k)
  retained : U.Retains D.parameter ξ
  active : ∀ i, ξ ≠ Fin.natAdd U.solved.result.n (U.solved.result.oldFree i)
  t : ℕ → ℕ
  strict : StrictMono t
  points : ∀ a, passage.paired.project
      (passage.position.input (U.solved.chart.map (U.image (t a)))) =
    J.past.position.input (J.result.anchors.point (U.selected (t a)))

theorem thin (z : Fin J.result.n) (last : z.val+1 = J.result.n)
    (off : D.parameter ≠ Fin.castAdd J.result.k z) : Nonempty (Thin J U) := by
  obtain ⟨ξ, retained, active⟩ := U.retained_parameter z last off (ScheduledWidthProjection.active _ D.extra)
  obtain ⟨P⟩ := J.past.mark.insertion U.retest.history J.uncut U.fresh_direction
  have good := U.retest.history.noCut J.uncut
  have send := (U.ratioGraph.inputs good).comp (U.solved.result.near_self.tendsto_source strictMono_id)
  obtain ⟨N, on⟩ := eventually_atTop.mp (send.eventually P.germ)
  refine ⟨⟨P, ξ, retained, active, fun a => a+N, fun _ _ h => Nat.add_lt_add_right h _, fun a => ?_⟩⟩
  exact (on (a+N) (Nat.le_add_left _ _)).self_of_nhds.trans
    (congrArg J.past.position.input (U.hit _))

namespace Thin

variable {U} (L : Thin J U)

abbrev result := U.solved.result.selectAnchors L.t L.strict
def clock := U.selected ∘ L.t
theorem grows : StrictMono L.clock := U.strict.comp L.strict
abbrev keptMark := L.passage.mark J.uncut (U.retest.history.noCut J.uncut)

def past : V.Past L.result := by
  let Z := L.passage.position
  let y : ScheduledPreparedPosition source (U.solved.result.n+U.solved.result.k) :=
    ⟨Z.before, Z.instruction, Z.input ∘ U.solved.chart.map, Z.index ∘ U.solved.chart.subsequence,
      Z.strict.comp U.solved.chart.strictMono⟩
  have mem : y ∈ U.solved.result.path := U.ratioGraph.plain.prior _ L.passage.member
  let z : ScheduledPreparedPosition source (L.result.n+L.result.k) :=
    ⟨y.before, y.instruction, y.input, y.index ∘ L.t, y.strict.comp L.strict⟩
  have keep : z ∈ L.result.path := List.mem_append_left _ (List.mem_map.mpr ⟨y, mem, rfl⟩)
  have old := U.index.trans (congrArg (· ∘ U.selected) J.past.indices)
  refine ⟨z, keep, L.keptMark.paired, J.past.clock ∘ L.clock, J.past.strict.comp L.grows,
    congrArg (· ∘ L.t) old, ?_, L.keptMark.readings, L.keptMark.transverse,
    L.keptMark.solved, L.keptMark.passive, L.keptMark.history⟩
  intro a
  exact (J.past.paired.comp_project L.passage.paired _).trans
    ((congrArg J.past.paired.project (L.points a)).trans (J.past.center _))

theorem uncut : L.result.NoCut :=
  (selected_moves U.solved.result (U.uncut J.uncut) _ L.strict).1

theorem graph : L.result.GraphRecipe :=
  U.solved.result.chain.graphRecipe_subsequence _ L.strict U.solved.graph

theorem family (all : ScheduledRebaseFamilies source) : ScheduledRetestFamily L.result :=
  (all U.prior).of_initial rfl

theorem count : L.result.k = J.result.k := U.solved.count.trans U.inputs

theorem degree : L.result.n = J.result.n := U.dimension

end Thin
end Terminal.Visit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
