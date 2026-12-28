import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterTarget
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFittedInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.PrefixSupport
/-! # A common reference chart for the center and the transverse width -/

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

/-- The receiving chart at the intended physical arguments with
exactly the lower reference records. Both widths are read on the
same underlying product. Source: `05-elimination.tex:233–269,387–400,750–767`. -/
structure Fit (R : V.Past E) (ν : FlagExponent E.m) (c : ℝ) where
  node : Fin E.m ↪o Fin R.position.before.m
  keeps : ∀ i, (node i).val = i.val
  selected : ℕ → ℕ
  strict : StrictMono selected
  change : R.position.before.Correction
  index : change.index = R.position.index ∘ selected
  points : ∀ a, change.result.anchors.point a = R.target (selected a)
  read : ∀ a, R.paired.AtPoint (R.target (selected a))
  rootClock : change.result.chain.index = E.chain.index ∘ selected
  start : change.result.chain.initial = E.chain.initial
  graph : change.result.GraphRecipe
  uncut : change.result.NoCut
  current : ScheduledCurrentRetest change.result
  positive : 0 < scheduledWidthExponent node ν l
  width : ∀ x ∈ E.field.core.realDomain,
    R.position.before.field.monomial (scheduledWidthExponent node ν l) (R.position.input x) =
      preparedCenterRoot E.field ν l x
  ratio : Tendsto (fun a =>
    change.result.field.monomial (scheduledWidthExponent node ν l) (change.result.anchors.point a) /
      preparedCenterRoot E.field ν l (E.anchors.point (selected a))) atTop (𝓝 1)
  input : Tendsto (fun a => scheduledSamples change.result (R.paired.slot V.widthSlot) a /
    change.result.field.monomial (scheduledWidthExponent node ν l) (change.result.anchors.point a))
      atTop (𝓝 c)

theorem fit (formation : ScheduledPreparedFormationOn source) (family : ScheduledRetestFamily E)
    (graph : E.GraphRecipe) (uncut : E.NoCut) (high : 1 < p) (hl : 0 < l)
    (ν : FlagExponent E.m) (positive : 0 < ν)
    (t : ℕ → ℕ) (ht : StrictMono t) (c : ℝ)
    (limit : Tendsto (fun a => scheduledSamples V.ambient.endpoint V.widthSlot (R.clock (t a)) /
      preparedCenterRoot E.field ν l (E.anchors.point (t a))) atTop (𝓝 c)) :
    Nonempty (R.Fit ν c) := by
  let base (a : ℕ) := preparedCenterRoot E.field ν l (E.anchors.point (t a))
  have pos (a : ℕ) : 0 < base a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  obtain ⟨M, hM, distance⟩ := R.target_bound high
  have K : 0 < |c| + 1 := by positivity
  have bound : ∀ᶠ a in atTop, dist (R.target (t a)) (R.position.input (E.anchors.point (t a))) ≤
      M * (|c| + 1) * base a := by
    filter_upwards [ht.tendsto_atTop.eventually distance,
      limit.abs.eventually (gt_mem_nhds (lt_add_one (|c|)))] with a le lt
    change |scheduledSamples V.ambient.endpoint V.widthSlot (R.clock (t a)) / base a| < _ at lt
    rw [abs_div, abs_of_pos (pos a), div_lt_iff₀ (pos a)] at lt
    rw [mul_assoc]
    exact le.trans (mul_le_mul_of_nonneg_left lt.le hM.le)
  obtain ⟨e, s, D, keep, hs, idx, good, points, clock, start, recipe, free, current, order, width, ratio⟩ :=
    scheduled_fitted_input formation family graph uncut R.position R.member ν positive l hl t ht
      (R.target ∘ t) (mul_pos hM K) bound
      (Eventually.of_forall fun _ _ => R.paired.line_free _ _ _ _)
      (ht.tendsto_atTop.eventually (R.target_read uncut))
  refine ⟨⟨e, keep, t ∘ s, ht.comp hs, D, idx, points, fun a => (good a).1,
    clock, start, recipe, free, current, order, width, ratio, ?_⟩⟩
  have divided := (limit.comp hs.tendsto_atTop).div ratio one_ne_zero
  rw [div_one] at divided
  refine divided.congr fun a => ?_
  have value : scheduledSamples D.result (R.paired.slot V.widthSlot) a =
      scheduledSamples V.ambient.endpoint V.widthSlot (R.clock (t (s a))) :=
    (congrArg (R.position.before.slots (R.paired.slot V.widthSlot)).value (points a)).trans (good a).2.1
  rw [value]
  exact div_div_div_cancel_right₀ (pos (s a)).ne' _ _

#print axioms fit

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
