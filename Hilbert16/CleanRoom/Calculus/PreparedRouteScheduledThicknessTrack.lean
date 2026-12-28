import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledParameterSquare
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveNear
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayParameter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleInstances
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessPull
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessRecords
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessSample
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessVisit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Retest.PrefixSupport
/-! # The derivative of the earlier inputs on a thickness graph -/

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


namespace Terminal.Visit.Thin

variable {T₀ : Terminal V} {D : T₀.Supply} {I : T₀.Occurrence D}
  {J : Visit I} {w : Fin (J.result.d+1)} {M : ℕ}
  {U : ScheduledThicknessOpening J.result w ((M+1) • D.exponent) 0}
  (L : Thin J U)

open ContinuousLinearMap

def push (a : ℕ) := U.pushed (L.t a)

def back (a : ℕ) (d : Space (L.result.n+L.result.k)) := U.retest.paired.project (L.push a d)

def column (a : ℕ) := fderiv ℝ L.past.position.input (L.result.anchors.point a)

theorem column_eq (a : ℕ) :
    L.column a =
      fderiv ℝ L.passage.position.input (U.solved.chart.map (U.image (L.t a))) ∘L L.push a := by
  obtain ⟨i, hi⟩ := U.ratioGraph.position
  have hx := U.solved.result.anchors.admissible (L.t a)
  have an : AnalyticAt ℝ U.solved.chart.map (U.image (L.t a)) :=
    U.solved.result.position_analytic hi _ hx
  have before := U.retest.result.position_analytic L.passage.member _ (U.solved.chart.admissible _ hx)
  exact fderiv_comp _ before.differentiableAt an.differentiableAt

theorem added (a : ℕ) (d : Space (L.result.n+L.result.k)) :
    L.column a d L.passage.parameter = L.push a d U.added := by
  rw [L.column_eq]
  exact scheduled_passive_derivative U.retest.history U.retest.graph U.fresh_direction
    L.passage.member L.passage.name _
    (U.solved.chart.admissible _ (U.solved.result.anchors.admissible (L.t a))) _

/-- Each old entry has the derivative obtained by projecting
back to the old chart, even when the new thickness varies.
Source: `05-elimination.tex:233–245,710–729,936–968`. -/
theorem derivative :
    ∀ᶠ a in atTop, ∀ d : Space (L.result.n+L.result.k),
      L.passage.paired.project (L.column a d) =
        fderiv ℝ J.past.position.input (J.result.anchors.point (L.clock a)) (L.back a d) := by
  have good := U.retest.history.noCut J.uncut
  have send := (U.ratioGraph.inputs good).comp (U.solved.result.near_self.tendsto_source strictMono_id)
  have on := send.eventually (L.passage.derivative U.retest.history J.uncut)
  filter_upwards [L.strict.tendsto_atTop.eventually on] with a h d
  rw [L.column_eq]
  refine (h (L.push a d)).trans ?_
  exact congrArg (fun y => fderiv ℝ J.past.position.input y (L.back a d)) (U.hit (L.t a))

theorem observation {q : ℕ} (S : Rows V q) :
    ∀ᶠ a in atTop, ∀ d, fderiv ℝ (L.past.observe S) (L.result.anchors.point a) d =
      fderiv ℝ (J.past.observe S) (J.result.anchors.point (L.clock a)) (L.back a d) := by
  filter_upwards [L.derivative] with a h d
  rw [← L.past.projected S, ← J.past.projected S]
  have pull := (J.past.paired.comp_project L.passage.paired (L.column a d)).trans
    (congrArg J.past.paired.project (h d))
  rw [(J.past.paired.comp L.passage.paired).project_eq, J.past.paired.project_eq] at pull
  exact congrArg (coordinateSelector (𝕜 := ℝ) S.pick) pull

private theorem single_entry {a b : ℕ} {f : Fin a → Fin b}
    (inj : Function.Injective f) (i j : Fin a) :
    (Pi.single j 1 : Space a) i = (Pi.single (f j) 1 : Space b) (f i) := by
  simp only [Pi.single_apply, inj.eq_iff]

theorem response_bound (a : ℕ) (d : Space (L.result.n+L.result.k))
    (on : L.passage.paired.project (L.column a d) = Pi.single I.parameter 1)
    {c : ℝ} (pos : 0 ≤ c) (small : |L.push a d U.added| ≤ c)
    (j : Fin (L.past.position.before.n+L.past.position.before.k)) :
    ‖L.column a d j - (Pi.single (L.records.g.position I.parameter) 1 : Space (L.past.position.before.n+L.past.position.before.k)) j‖ ≤ c := by
  have one : U.retest.result.n+U.retest.result.k = J.result.n+J.result.k+1 := by
    rw [U.size, U.inputs]
    omega
  by_cases kept : j ∈ range L.passage.paired.position
  · obtain ⟨i, rfl⟩ := kept
    have eq := congrFun on i
    rw [L.passage.paired.project_eq] at eq
    change L.column a d (L.passage.paired.position i) = _ at eq
    change ‖L.column a d (L.passage.paired.position i) -
      (Pi.single (L.passage.paired.position I.parameter) 1 : Space (L.past.position.before.n+L.past.position.before.k)) (L.passage.paired.position i)‖ ≤ c
    have same := eq.trans (single_entry L.passage.paired.position_injective i I.parameter)
    exact (congrArg norm (sub_eq_zero.mpr same)).trans_le ((norm_zero : ‖(0:ℝ)‖ = 0).trans_le pos)
  have eq := scheduled_only_extra _ (L.passage.size one) L.passage.extra j kept
  have diff : j ≠ L.records.g.position I.parameter := fun h => kept ⟨_, h.symm⟩
  rw [Pi.single_eq_of_ne diff, sub_zero, eq, L.added, Real.norm_eq_abs]
  exact small


end Terminal.Visit.Thin

#print axioms Terminal.Visit.Thin.column_eq
#print axioms Terminal.Visit.Thin.added
#print axioms Terminal.Visit.Thin.derivative
#print axioms Terminal.Visit.Thin.observation
#print axioms Terminal.Visit.Thin.response_bound

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
