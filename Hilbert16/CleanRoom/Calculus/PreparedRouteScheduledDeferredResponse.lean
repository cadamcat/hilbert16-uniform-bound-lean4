import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFlatUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNestedMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixBoxes
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixForward
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # A physical response to the realized floor -/

set_option autoImplicit false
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


namespace Terminal

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}

/-- The retained inputs of the terminal equation, read on the
physical chart at the end of a pending sequence of thickness steps.
The terminal occurrence and the present one have independent
products. The projected reference does not include new thickness
parameters.
Source: `05-elimination.tex:636–658,836–861,946–968,984–1016`. -/
structure Records (I : T₀.Occurrence D) (R : V.Past E) where
  t : ℕ → ℕ
  strict : StrictMono t
  clock : R.clock = T₀.clock ∘ D.base.index ∘ D.s ∘ t
  g : ScheduledPreparedRetention I.position.before R.position.before
  pass : g.Passive
  reads : ∀ᶠ x in R.position.before.sourceFilter, ∀ᶠ y in 𝓝 x, g.AtPoint y
  project : ∀ y : Space (R.position.before.n+R.position.before.k),
    R.paired.project y = T₀.mark.paired.project (I.paired.project (g.project y))
  fresh : g.position I.parameter ∉ range R.paired.position
  ξ : Fin (E.n+E.k)
  active : ∀ i, ξ ≠ Fin.natAdd E.n (E.oldFree i)
  history : ScheduledPreparedRetention.Iterated I.position.before g

namespace Records

variable {R} (J : Records I R)

def ρ := cost (T₀ := T₀) D ∘ J.t

def Accurate (a : ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop, dist
    (I.paired.project (J.g.project (R.position.input (E.anchors.point j))))
    (T₀.center (D.base.index (D.s (J.t j)))) ≤ K * J.ρ j ^ a ∧
    dist (R.position.input (E.anchors.point j) (J.g.position I.parameter))
      (D.chart.anchors.point (D.s (J.t j)) D.parameter) ≤ K * J.ρ j ^ a

/-- All prefix radii and derivative powers can be specified
uniformly for a finite request. The estimates use the actual
earlier inputs of the chosen chart.
Source: `05-elimination.tex:403–426,486–506,636–673`. -/
def Prefixes (k : ℕ) : Prop :=
  ∀ (cap : ℕ)
    (y : ∀ p : ScheduledPreparedPosition source (E.n+E.k), ℕ → Space (p.before.n+p.before.k))
    (power : ScheduledPreparedPosition source (E.n+E.k) → ℕ)
    (width : ScheduledPreparedPosition source (E.n+E.k) → ℝ),
    (∀ p ∈ E.path, power p ≤ cap ∧ 0 < width p) →
    (∀ p ∈ E.path, ∀ᶠ a in atTop,
      dist (p.input (E.anchors.point a)) (y p a) ≤ width p / 2 * J.ρ a ^ power p ∧
        p.input (E.anchors.point a) ∈ frozenSlice p.before.oldFree (y p) a) →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, ∀ x ∈ E.sourceBall (J.ρ a ^ (cap+1)) a,
      ∀ p ∈ E.path, ScheduledPreparedEndpoint.ControlledAt (E := E) p (max k 2 + 1) K x ∧
        p.input x ∈ ball (y p a) (width p * J.ρ a ^ power p) ∩ frozenSlice p.before.oldFree (y p) a

theorem positive (a : ℕ) : 0 < J.ρ a := cost_pos (T₀ := T₀) D _

theorem small : Tendsto J.ρ atTop (𝓝 0) :=
  (cost_small (T₀ := T₀) D).comp J.strict.tendsto_atTop

theorem prefixes (uncut : E.NoCut) (k : ℕ) : J.Prefixes k :=
  fun cap => E.near_self.prefix_boxes strictMono_id uncut (max k 2) cap
    (Eventually.of_forall J.positive) J.small

end Records

/-- The order of the field error and the required order of
derivatives are given before the inverse bound. The last argument
is the requested accuracy of the preassigned records.
Source: `05-elimination.tex:636–673,836–861,870–902,946–968`. -/
structure Answer (I : T₀.Occurrence D) (μ : FlagExponent I.position.before.m)
    (M k' N a : ℕ) where
  result : ScheduledPreparedEndpoint source
  past : V.Past result
  records : Records I past
  graph : result.GraphRecipe
  uncut : result.NoCut
  family : ScheduledRetestFamily result
  degree : result.n ≤ n+1
  size : result.n+result.k = n+k+1
  flat : past.Flat (raiseExponent records.g.node μ) M
  charges : past.PaidIn records.ρ
  q : ℕ
  rows : Rows V q
  count : q+1+k₀ = result.n+result.k
  inverse : past.WithParameter rows records.ξ records.ρ N
  accuracy : records.Accurate a
  derivative : past.Response rows records.ξ (Pi.single (records.g.position I.parameter) 1) records.ρ a
  prefixes : records.Prefixes k'

def Deferred (T₀ : Terminal V) : Prop :=
  ∀ (D : T₀.Supply) (I : T₀.Occurrence D), I.Aligned →
    ∀ μ : FlagExponent I.position.before.m, 0 < μ →
      HEq (exponentCoordinates I.position.before.m μ) (exponentCoordinates D.chart.m D.exponent) →
      ∀ M k' : ℕ, ∃ N : ℕ, ∀ a : ℕ, Nonempty (Answer I μ M k' N a)

end Terminal

#print axioms Terminal.Records.positive
#print axioms Terminal.Records.small
#print axioms Terminal.Records.prefixes
#print axioms Terminal.Deferred

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
