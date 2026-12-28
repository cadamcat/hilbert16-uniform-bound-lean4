import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFollowReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveNear
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturnedClose
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # Comparing a returned sample with the passive terminal retest -/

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


namespace Terminal.Records

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
    {R} (J : Records I R)

open private Terminal.Promotion.Returned.including_parameter from
  Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReturnedClose

def index := D.s ∘ J.t
def terminalIndex := D.base.index ∘ J.index

theorem grows : StrictMono J.index := D.strict.comp J.strict
theorem terminal_grows : StrictMono J.terminalIndex := D.base.strict.comp J.grows

def initial (a : ℕ) := I.position.input (D.chart.anchors.point (J.index a))
def realized (a : ℕ) := J.g.project (R.position.input (E.anchors.point a))

theorem initial_near : I.position.before.NearSamples (I.position.index ∘ J.index) J.initial := by
  have on := (D.chart.chain.suffix_balls (uncut_chart D) I.position I.member).near_samples
  exact fun ε pos => J.grows.tendsto_atTop.eventually (on ε pos)

theorem frozen :
    ∀ᶠ a in atTop, ∀ i, J.realized a (Fin.natAdd I.position.before.n (I.position.before.oldFree i)) =
      J.initial a (Fin.natAdd I.position.before.n (I.position.before.oldFree i)) := by
  have near := (T₀.last.chain.suffix_balls T₀.uncut T₀.mark.position T₀.mark.member).near_samples
  filter_upwards [J.grows.tendsto_atTop.eventually (marked_projection (T₀ := T₀) (D := D) I),
      J.terminal_grows.tendsto_atTop.eventually (near 1 one_pos),
      J.terminal_grows.tendsto_atTop.eventually (T₀.near 1 one_pos)] with a hit old here i
  have agree : T₀.mark.paired.project (I.paired.project (J.realized a)) =
      T₀.mark.paired.project (T₀.center (J.terminalIndex a)) := by
    refine (J.project _).symm.trans ((R.center a).trans ?_)
    rw [J.clock]
    exact (T₀.meet _).symm
  have one := ScheduledWidthProjection.same_free T₀.mark.paired agree i
  have both : I.paired.project (J.realized a) (Fin.natAdd T₀.mark.position.before.n
      (T₀.mark.position.before.oldFree i)) = I.paired.project (J.initial a)
      (Fin.natAdd T₀.mark.position.before.n (T₀.mark.position.before.oldFree i)) := by
    have read : I.paired.project (J.initial a) =
        T₀.mark.position.input (T₀.last.anchors.point (J.terminalIndex a)) := hit
    rw [read]
    exact one.trans ((here.2 i).trans (old.2 i).symm)
  change I.paired.project (J.realized a) (Fin.natAdd (T₀.mark.atCorrection D.base).position.before.n
    ((T₀.mark.atCorrection D.base).position.before.oldFree i)) =
    I.paired.project (J.initial a) (Fin.natAdd (T₀.mark.atCorrection D.base).position.before.n
    ((T₀.mark.atCorrection D.base).position.before.oldFree i)) at both
  simp only [ScheduledPreparedRetention.project, Fin.append_right, I.paired.originalFree] at both
  exact both

/-- At the original independent position even a first-order
accuracy request suffices to compare the two width factors.
Source: `05-elimination.tex:120–155,870–898,984–1016`. -/
theorem close {a : ℕ} (depth : 1 ≤ a) (accuracy : J.Accurate a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ b in atTop, dist (J.realized b) (J.initial b) ≤ B * J.ρ b := by
  obtain ⟨K, pos, on⟩ := accuracy
  have fp := D.positive
  refine ⟨K + D.factor, by positivity, ?_⟩
  have only := scheduled_only_extra I.paired (I.size D.size) I.extra
  filter_upwards [on, J.grows.tendsto_atTop.eventually (marked_projection (T₀ := T₀) (D := D) I),
    J.terminal_grows.tendsto_atTop.eventually (T₀.error 1), J.small.eventually (ge_mem_nhds one_pos)]
    with b bound proj tiny unit
  have hp := J.positive b
  have le : K * J.ρ b ^ a ≤ K * J.ρ b :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hp.le unit depth).trans_eq (pow_one _)) pos
  rw [add_mul]
  apply Terminal.Promotion.Returned.including_parameter I.paired only
  · have eq : I.paired.project (J.initial b) =
        T₀.mark.position.input (T₀.last.anchors.point (J.terminalIndex b)) := proj
    rw [eq]
    refine (dist_triangle _ (T₀.center (J.terminalIndex b)) _).trans
      (add_le_add (bound.1.trans le) ?_)
    rw [dist_eq_norm]
    have same : D.factor * J.ρ b = V.width.value (T₀.clock (J.terminalIndex b)) :=
      mul_div_cancel₀ _ fp.ne'
    rw [same]
    exact tiny.trans_eq (pow_one _)
  · have eq : J.initial b I.parameter = D.chart.anchors.point (J.index b) D.parameter :=
      scheduled_passive_entry D.history (chart_graph D) D.extra I.member I.name _
        (D.chart.anchors.admissible _)
    rw [eq, realized, J.g.project_eq]
    exact (bound.2.trans le).trans (le_add_of_nonneg_right (mul_pos fp hp).le)


end Terminal.Records

#print axioms Terminal.Records.grows
#print axioms Terminal.Records.terminal_grows
#print axioms Terminal.Records.initial_near
#print axioms Terminal.Records.frozen
#print axioms Terminal.Records.close

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
