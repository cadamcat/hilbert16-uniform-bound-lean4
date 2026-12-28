import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibratedPromotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierUncut
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPromotionWeights
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The physical reference for promotion of the transverse sample -/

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

/-- The references for a new promotion. Selection leaves the
earlier records unchanged and measures the original absolute
transverse derivative. No bound by a center monomial is required.
Source: `05-elimination.tex:387–400,818–849`. -/
structure PromotionReference (R : V.Past E) where
  floor : V.TransverseFloor
  selected : ℕ → ℕ
  strict : StrictMono selected
  change : R.position.before.Correction
  index : change.index = R.position.index ∘ selected
  clock : change.result.chain.index = E.chain.index ∘ selected
  points : ∀ a, change.result.anchors.point a = R.target (selected a)
  graph : change.result.GraphRecipe
  uncut : change.result.NoCut
  current : ScheduledCurrentRetest change.result
  observed : ∀ a, |scheduledSamples change.result (R.paired.slot V.widthSlot) a| =
    V.width.value (R.clock (selected a))

theorem promotion_reference (floor : V.TransverseFloor) (family : ScheduledRetestFamily E) (graph : E.GraphRecipe)
    (uncut : E.NoCut) : Nonempty R.PromotionReference := by
  obtain ⟨_, _, _, _, start, good⟩ := E.chain.suffix_map R.position R.member
  have previous := E.chain.earlier_uncut uncut R.position R.member
  obtain ⟨s, Z, hs, idx, points, read⟩ :=
    (R.near_target uncut).correct R.position.strict previous (R.target_read uncut)
  have old := Z.uncut previous
  have recipe := Z.graph (good graph)
  refine ⟨⟨floor, s, hs, Z, idx, ?_, points, recipe, old, family _ (Z.initial.trans start) recipe old, ?_⟩⟩
  · rw [Z.clock, idx, E.chain.path_index R.position R.member]
    rfl
  · intro a
    have result : scheduledSamples Z.result (R.paired.slot V.widthSlot) a =
        scheduledSamples V.ambient.endpoint V.widthSlot (R.clock (s a)) :=
      (congrArg (R.position.before.slots (R.paired.slot V.widthSlot)).value (points a)).trans (read a).2.1
    rw [result]
    exact (V.ambient_width _).symm.trans (floor _).symm

namespace PromotionReference

variable {R} (U : R.PromotionReference)

def values := scheduledSamples U.change.result (R.paired.slot V.widthSlot)

theorem calibrate :
    ∃ Q : ScheduledPromotionReplay U.change.result
      (packetOrdinaryFlag U.change.result.field.core U.change.result.anchors) U.values,
      ScheduledRebasedStart Q.extension Q.result ∧ Nonempty Q.Calibrated := by
  have zero : Tendsto U.values atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      ((V.width.tends_zero.comp (R.strict.comp U.strict).tendsto_atTop).congr fun a => ?_)
    rw [Real.norm_eq_abs]
    exact (U.observed a).symm
  have ne : ∀ᶠ a in atTop, U.values a ≠ 0 := by
    refine Eventually.of_forall fun a => abs_pos.mp ?_
    exact (V.width.positive _).trans_eq (U.observed a).symm
  obtain ⟨Q, _, start, _, cal⟩ := U.current.calibrate U.graph U.uncut U.values zero ne
  exact ⟨Q, start, cal⟩

end PromotionReference

#print axioms promotion_reference
#print axioms PromotionReference.calibrate

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
