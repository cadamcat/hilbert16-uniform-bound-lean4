import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterScalar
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationNormalization.LeadingNormalization
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # The original scalar and scale tuple after a corrected replay -/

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


def oldNode : Fin m ↪o Fin Z.result.m :=
  (R.paired.node.trans X.node).trans L.complete.oldNode

/-- All scales in the original normalization are evaluated at
the true physical inputs, also after correction. The distinguished
scalar still reads the original root on the same product.
Source: `05-elimination.tex:233–269,387–400,790–816`. -/
theorem original_inputs :
    ∀ᶠ x in Z.result.sourceFilter,
      let y := R.paired.project (L.physical x)
      y ∈ (Y 0).core.realDomain ∧
        (Z.result.slots 0).value x = (Y 0).value y ∧
        ∀ j : Fin m, Z.result.field.scale x (oldNode (R := R) L Z j) = (Y 0).scale y j := by
  have maps := L.corrected_inputs Z
  have past := (X.maps.tendsto_source X.strict).comp maps
  filter_upwards [(Z.uncut L.pair.uncut).source_inside, maps.eventually X.reads, past.eventually R.readings]
    with x hx h hh
  let y := R.paired.project (L.physical x)
  have read := h.self_of_nhds
  have kept := hh.self_of_nhds
  have old : y ∈ C.center.ambient.endpoint.field.core.realDomain := kept.original
  have sum : y ∈ (C.sum.stored 0).core.realDomain := C.center.read.storedMap.admissible y old
  have initial : y ∈ (Y 0).core.realDomain := C.sum.storedMap.admissible y sum
  refine ⟨initial, ?_, ?_⟩
  · have eq : Z.result.chain.rootMap.map x = H.rootMap.map y :=
      (L.root _ hx).trans (read.2.2.trans kept.map)
    exact (Z.result.chain.rootMap.actual_pullback _ hx).trans
      ((congrArg P.value eq).trans (H.rootMap.actual_pullback _ initial).symm)
  · intro j
    exact (L.complete.current_scale _ hx (X.node (R.paired.node j))).trans
      ((read.2.1 _).trans ((kept.scale _).trans ((C.center.read.storedMap.current_scale y old j).trans
        (C.sum.storedMap.current_scale y sum j))))

def restoredExponent (α : Space m) : FlagExponent Z.result.m :=
  raiseExponent (oldNode (R := R) L Z) (exponentOfCoordinates m α) +
    p • exponentOfCoordinates Z.result.m L.pair.width

theorem original_division (α : Space m) {b : Fin (d+1)} {h : Fin (Z.result.d+1)}
    (factor : ∀ x ∈ (Y 0).core.realDomain,
      (Y i).value x = (Y b).value x * Real.exp (∑ j, α j * (Y 0).scale x j))
    (read : ∀ᶠ x in Z.result.sourceFilter, (Z.result.slots h).value x =
      (Y b).value (R.paired.project (L.physical x))) :
    ∀ᶠ x in Z.result.sourceFilter,
      (Y i).value (R.paired.project (L.physical x)) / monomialValue L.result.field L.pair.width x ^ p =
        (Z.result.slots h).value x / Z.result.field.monomial (restoredExponent (R := R) L Z α) x := by
  filter_upwards [original_inputs (R := R) L Z, read] with x test hx
  let y := R.paired.project (L.physical x)
  have prior : Z.result.field.monomial
      (raiseExponent (oldNode (R := R) L Z) (exponentOfCoordinates m α)) x =
      Real.exp (-(∑ j, α j * (Y 0).scale y j)) := by
    simp only [RealPacketField.monomial, raiseExponent, exponentCoordinates_ofCoordinates,
      extendScaleCoefficient_sum]
    exact congrArg (fun r : ℝ => Real.exp (-r)) (Finset.sum_congr rfl fun j _ =>
      congrArg (α j * ·) (test.2.2 j))
  have width : Z.result.field.monomial (exponentOfCoordinates Z.result.m L.pair.width) x =
      monomialValue L.result.field L.pair.width x := by
    change L.result.field.monomial (exponentOfCoordinates L.result.m L.pair.width) x = _
    simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates, monomialValue]
  change (Y i).value y / monomialValue L.result.field L.pair.width x ^ p =
    (Z.result.slots h).value x / Z.result.field.monomial (restoredExponent (R := R) L Z α) x
  erw [factor _ test.1, hx, restoredExponent, Hilbert16.EliminationNormalization.monomial_add,
    scheduled_monomial_power Z.result, width, prior, Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul]

#print axioms original_inputs
#print axioms original_division

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
