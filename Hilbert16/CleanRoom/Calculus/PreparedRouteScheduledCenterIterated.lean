import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixIterated
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.BlockLiteralFactors
import Hilbert16.FlagSequences.ExponentTransport
/-! # Transporting a marked equation along successive retests -/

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

open Hilbert16.FlagSequences


namespace Mark

variable {D : ScheduledPreparedEndpoint source} (M : Mark V E)

/-- Agreement is a germ on the last independent product, before
the remaining solves. The two-sided bounds retain their original
starting position throughout the successive insertions.
Source: `05-elimination.tex:233–269,387–400,436–461,653–673`. -/
theorem iterated_retest (formation : ScheduledPreparedFormationOn source) (old : E.NoCut)
    {g : ScheduledPreparedRetention E D} (history : ScheduledPreparedRetention.Iterated E g) :
    ∃ Q : Mark V D, (∀ᶠ x in D.sourceFilter, Q.input =ᶠ[𝓝 x] M.input ∘ g.project) ∧
      ∀ β, M.Paid β → Q.Paid (extendScaleCoefficient g.node β) := by
  induction history with
  | start =>
    refine ⟨M, Eventually.of_forall fun x => Eventually.of_forall fun y => ?_, fun β cost => ?_⟩
    · exact congrArg M.input (show (ScheduledPreparedRetention.identity E).project y = y from
        Fin.append_castAdd_natAdd).symm
    · have eq : extendScaleCoefficient (ScheduledPreparedRetention.identity E).node β = β := by
        funext j
        exact extendScaleCoefficient_old (ScheduledPreparedRetention.identity E).node _ j
      rw [eq]
      exact cost
  | @next D J p q s compare prior step ih =>
    obtain ⟨P, first, costs⟩ := ih
    obtain ⟨Q, last, paid⟩ := P.retest (step.leading formation) (prior.noCut old)
    refine ⟨Q, ?_, fun β h => ?_⟩
    · filter_upwards [last, (q.project_source step.1).eventually first] with x hx prev
      filter_upwards [hx, (q.project_analytic x).continuousAt.tendsto.eventually prev] with y on before
      exact on.trans (before.trans (congrArg M.input (p.comp_project q y).symm))
    · have next := paid _ (costs β h)
      erw [extendScaleCoefficient_comp p.node q.node (p.comp q).node (fun _ => rfl) β]
      exact next

end Mark

#print axioms Mark.iterated_retest

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
