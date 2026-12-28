import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPhysical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Reading the old scalar on the completed physical product -/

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


variable {R} {D : ScheduledPreparedEndpoint source} {extra order target : ℕ}
  {X : ScheduledTransverseInput R.position.before D (R.paired.slot V.widthSlot) extra}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {s : ℕ → ℕ}
  (L : ScheduledComparedLift E D R.position X ν r s order target)
  (Z : L.result.Correction)

/-- All the original slots can be read on the corrected product.
The equality is on a neighborhood at each independent point and
therefore also gives every fixed derivative of the scalar.
Source: `05-elimination.tex:233–269,387–400,750–802`. -/
theorem corrected_slot (j : Fin (C.center.ambient.endpoint.d+1)) :
    ∃ a : Fin (Z.result.d+1), ∀ᶠ x in Z.result.sourceFilter,
      (Z.result.slots a).value =ᶠ[𝓝 x]
        (C.center.ambient.endpoint.slots j).value ∘ R.paired.project ∘ L.physical := by
  obtain ⟨a, read⟩ := L.keeps (X.slot (R.paired.slot j))
  have maps := L.corrected_inputs Z
  have past := (X.maps.tendsto_source X.strict).comp maps
  refine ⟨a, ?_⟩
  filter_upwards [(Z.uncut L.pair.uncut).source_inside, maps.eventually X.smooth,
    maps.eventually X.reads, past.eventually R.readings] with x hx smooth eq h
  have an := (L.complete.analytic x hx).continuousAt
  have old := smooth.continuousAt.comp an
  filter_upwards [Z.result.field.core.realDomain_open.mem_nhds hx, an.eventually eq,
    old.eventually h] with y hy heads values
  exact (read _ hy).trans ((heads.1 _).trans (values.value j))

theorem original_slot (j : Fin (d+1)) :
    ∃ a : Fin (Z.result.d+1), ∀ᶠ x in Z.result.sourceFilter,
      (Z.result.slots a).value =ᶠ[𝓝 x] (Y j).value ∘ R.paired.project ∘ L.physical := by
  obtain ⟨a, read⟩ := corrected_slot (R := R) L Z j.castSucc.castSucc
  have maps := L.corrected_inputs Z
  have past := (X.maps.tendsto_source X.strict).comp maps
  refine ⟨a, ?_⟩
  filter_upwards [read, (Z.uncut L.pair.uncut).source_inside, maps.eventually X.smooth,
    past.eventually R.readings] with x h hx smooth eq
  have old := smooth.continuousAt.comp (L.complete.analytic x hx).continuousAt
  filter_upwards [h, old.eventually eq] with y hy values
  have inside := values.original
  exact hy.trans ((C.center.read.stored_old_value j.castSucc inside).trans
    (C.sum.stored_old_value j (C.center.read.storedMap.admissible _ inside)))

#print axioms corrected_slot
#print axioms original_slot

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
