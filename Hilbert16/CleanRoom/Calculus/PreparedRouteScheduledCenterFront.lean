import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixAnalytic
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.ReverseTaylor
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationBounds.TaylorAtoms
import Hilbert16.Retest.PrefixSupport
/-! # The last vanishing derivative on the two physical inputs -/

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


theorem read_front (V : C.VisibleCall) (x : Space (n+1+k))
    (hx : x ∈ C.center.ambient.endpoint.field.core.realDomain) :
    (C.center.ambient.endpoint.slots V.widthSlot).value x =
      ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value x := by
  have inside := C.center.read.storedMap.admissible x hx
  have same := Hilbert16.EliminationBounds.ambientJet_congr_on
    (C.sum.stored 0).core.realDomain_open (List.replicate (p-1) (Fin.castAdd k (Fin.last n)))
    (C.sum.stored_old_value i) inside
  change (C.center.read.stored (Fin.last (d+1+1))).value x = _
  rw [C.center.read.stored_result_value hx]
  exact (congrFun (eval_iterate_deriv (.base i.castSucc) (Fin.last n)
    (fun j => (C.sum.stored j).value) (C.sum.stored 0).scale (p-1)) x).trans same

theorem at_center (uncut : E.NoCut) :
    ∀ᶠ x in E.sourceFilter, ∀ᶠ y in 𝓝 x,
      ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value (R.mark.input y) = 0 := by
  have maps := (E.chain.suffix_balls uncut R.position R.member).tendsto_source R.position.strict
  filter_upwards [uncut.source_inside, maps.eventually R.readings] with x hx h
  have an := (E.position_analytic R.member x hx).continuousAt
  filter_upwards [E.field.core.realDomain_open.mem_nhds hx, an.eventually h] with y hy on
  exact (read_front V _ on.original).symm.trans ((on.value V.widthSlot).symm.trans
    (E.chain.suffix_equation R.position R.member _ R.solved y hy))

variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)
  (Z : L.result.Correction)

/-- Evaluate the original derivative in the original variable
on the complete corrected graph. The width is the monomial of
this graph, including the actual record dependence.
Source: `05-elimination.tex:319–337,345–378,765–790`. -/
theorem at_actual :
    ∀ᶠ x in Z.result.sourceFilter, ∀ᶠ y in 𝓝 x,
      ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value
        (R.paired.project (L.physical y)) =
          r (packetOrdinaryInput (L.complete.map y)) * monomialValue L.result.field L.pair.width y := by
  have maps := L.corrected_inputs Z
  have past := (X.maps.tendsto_source X.strict).comp maps
  filter_upwards [(Z.uncut L.pair.uncut).source_inside, maps.eventually X.smooth,
    maps.eventually X.reads, past.eventually R.readings] with x hx smooth eq h
  have an := (L.complete.analytic x hx).continuousAt
  have old := smooth.continuousAt.comp an
  filter_upwards [Z.result.field.core.realDomain_open.mem_nhds hx, an.eventually eq,
    old.eventually h] with y hy heads values
  exact (read_front V _ values.original).symm.trans ((values.value V.widthSlot).symm.trans
    ((heads.1 _).symm.trans (L.equation y hy)))

#print axioms read_front
#print axioms at_center
#print axioms at_actual

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
