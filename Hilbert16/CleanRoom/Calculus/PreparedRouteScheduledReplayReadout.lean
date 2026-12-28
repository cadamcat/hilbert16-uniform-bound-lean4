import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchPower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayOutputs
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorExecution
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLineAfter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorUnitStore
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The combined transverse and lower maps of the replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.Retest
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula Hilbert16.FlagSequences
open scoped Topology

variable {T : Type} {m n k t : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D : ScheduledPreparedEndpoint source} {w : Fin (D.d + 1)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {v : Fin t → Space (D.n + D.k) → ℝ}

variable {U E : ScheduledPreparedEndpoint source} {used : ∀ l : ℕ, Set (Space l)}

variable {L : ScheduledTaylorLeaves U D ν (used U.m)}
  {axis : Fin D.n} {extra : ℕ} [Finite ↥(used U.m)]


namespace ScheduledTaylorExecution

variable {A₀ : ScheduledTaylorLine L axis extra}
  {old : Space (E.n+E.k) → Space (U.n+U.k)} {s : ℕ → ℕ} {requested : ℕ}
  (X : ScheduledTaylorExecution (used := used) (E := E) A₀ w r old s requested)

def complete : RealPacketMap D.field X.result.field :=
  (X.batch.composite X.graph).toRealPacketMap.comp X.span.pull

def clock := (X.batch.composite X.graph).subsequence ∘ X.span.clock

theorem strict : StrictMono X.clock :=
  (X.batch.composite X.graph).strictMono.comp X.span.strict

theorem indices : X.result.chain.index = D.chain.index ∘ X.clock := by
  refine X.span.index.trans ?_
  rw [X.graph.index]
  exact congrArg (fun h => (h ∘ X.graph.chart.subsequence) ∘ X.span.clock) X.batch.index

theorem root (x) (hx : x ∈ X.result.field.core.realDomain) :
    X.result.chain.rootMap.map x = D.chain.rootMap.map (X.complete.map x) := by
  have inside := X.span.pull.admissible _ hx
  refine (congrFun X.span.root x).trans ((X.graph.root _ inside).trans ?_)
  refine (X.batch.root _ (X.graph.chart.admissible _ inside)).trans ?_
  change _ = D.chain.rootMap.map ((X.batch.composite X.graph).map (X.span.pull.map x))
  rw [X.batch.composite_map]

private theorem same_exponent {m M : ℕ} (e : Fin m ↪o Fin M) (h : M = m)
    (keep : ∀ i, (e i).val = i.val) (β : Space m) (δ : Space M) (eq : HEq δ β) :
    δ = extendScaleCoefficient e β := by
  subst M
  obtain rfl := eq_of_heq eq
  funext i
  have hi : e i = i := Fin.ext (keep i)
  exact (congrArg (extendScaleCoefficient e _) hi.symm).trans
    (extendScaleCoefficient_old e _ i) |>.symm

theorem width (x) (hx : x ∈ X.result.field.core.realDomain) :
    monomialValue X.result.field X.final.width x =
      D.field.monomial ν (X.complete.map x) := by
  have eq := same_exponent X.span.pull.oldNode X.span.scale X.span.node
    (X.batch.widthExponent X.graph) X.final.width X.span.width
  rw [eq, scheduled_monomial_map (D := X.graph.result) (E := X.result) X.span.pull _ x hx]
  exact X.batch.width_read X.graph _ (X.span.pull.admissible _ hx)

theorem equation (x) (hx : x ∈ X.result.field.core.realDomain) :
    (D.slots w).value (X.complete.map x) =
      r (packetOrdinaryInput (X.complete.map x)) * monomialValue X.result.field X.final.width x := by
  rw [X.width x hx]
  exact X.batch.equation X.graph _ (X.span.pull.admissible _ hx)

theorem ordinary (x) (i : Fin U.n) :
    X.complete.map x (Fin.castAdd D.k (A₀.ordinary i)) =
      X.span.pull.map x (Fin.castAdd X.graph.result.k (A₀.ord X.batch X.graph i)) := by
  change (X.batch.composite X.graph).map _ _ = _
  rw [X.batch.composite_map]
  exact X.graph.ordinary _ _ _ (A₀.shift i).symm

/-- The derivatives are those of the completed map including all
dependencies through the substituted transverse equation.
Source: `05-elimination.tex:319–337,383–400`. -/
theorem jets {order target : ℕ} (le : order + (target + 1) ≤ requested) :
    ∀ᶠ x in X.result.sourceFilter, ∀ i : Fin U.n, ∀ j ≤ order,
      ‖iteratedFDeriv ℝ j (fun y =>
          X.complete.map y (Fin.castAdd D.k (A₀.ordinary i)) -
          old (X.final.input y) (Fin.castAdd U.k i)) x‖ ≤
        monomialValue X.result.field X.final.width x ^ target := by
  simp only [X.ordinary]
  exact X.span.ordinary_jets le

#print axioms strict
#print axioms indices
#print axioms root
#print axioms width
#print axioms equation
#print axioms ordinary
#print axioms jets

end ScheduledTaylorExecution
end Hilbert16.CleanRoom.Route
