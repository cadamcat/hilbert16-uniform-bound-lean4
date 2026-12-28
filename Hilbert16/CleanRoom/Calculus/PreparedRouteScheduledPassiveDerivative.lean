import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveEntry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveTangent
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFree
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # The independent record derivative of the passive retest -/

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


namespace Mark.Insertion

variable {M : Mark V E} {D : ScheduledPreparedEndpoint source} {r : ScheduledPreparedRetention E D}
    {s : ℕ → ℕ} {ξ : Fin (D.n+D.k)} (I : M.Insertion r ξ)
    {compare : ScheduledPreparedRetention.SlotComparison source}

theorem size (one : D.n+D.k = E.n+E.k+1) :
    I.position.before.n + I.position.before.k = M.position.before.n + M.position.before.k + 1 := by
  have count := (scheduled_suffix_free I.member).1
  have kept := (scheduled_suffix_free M.member).1
  have ord : E.n ≤ D.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding r.ordinary
  have prior : M.position.before.n ≤ I.position.before.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding I.paired.ordinary
  have balance := I.matched.2.2.2
  omega

theorem derivative (whole : r.Chronological s compare) (old : E.NoCut) :
    ∀ᶠ x in D.sourceFilter, ∀ v : Space (D.n+D.k),
      I.paired.project (fderiv ℝ I.position.input x v) =
        fderiv ℝ M.position.input (r.project x) (r.project v) := by
  filter_upwards [I.germ, (whole.noCut old).source_inside, (r.project_source whole.1).eventually old.source_inside]
    with x h hx hy
  have germ : I.paired.project ∘ I.position.input =ᶠ[𝓝 x] M.position.input ∘ r.project := h
  have right := (E.position_analytic M.member _ hy).differentiableAt
  rw [I.paired.project_eq, r.project_eq] at germ ⊢
  rw [r.project_eq] at right
  have eq := germ.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ (ContinuousLinearMap.differentiableAt _)
    (D.position_analytic I.member x hx).differentiableAt, fderiv_comp _ right
    (ContinuousLinearMap.differentiableAt _), ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv] at eq
  exact fun v => congrArg (fun L : Space (D.n+D.k) →L[ℝ] Space (M.position.before.n+M.position.before.k) =>
    L v) eq

/-- At fixed physical input only the inserted row moves.
This is the initial record estimate, on the full product.
Source: `05-elimination.tex:636–658,836–861,946–968`. -/
theorem parameter_derivative (whole : r.Chronological s compare) (old : E.NoCut)
    (graph : D.GraphRecipe) (fresh : ξ ∉ range r.position) (one : D.n+D.k = E.n+E.k+1) :
    ∀ᶠ x in D.sourceFilter, fderiv ℝ I.position.input x (Pi.single ξ 1) = Pi.single I.parameter 1 := by
  filter_upwards [I.derivative whole old, (whole.noCut old).source_inside] with x read hx
  refine ScheduledWidthProjection.only_parameter _ (I.size one) I.extra ?_ ?_
  · rw [read, (ScheduledWidthProjection.single r fresh).2, map_zero]
  · rw [scheduled_passive_derivative whole graph fresh I.member I.name x hx, Pi.single_eq_same]

end Mark.Insertion

#print axioms Mark.Insertion.size
#print axioms Mark.Insertion.derivative
#print axioms Mark.Insertion.parameter_derivative

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
