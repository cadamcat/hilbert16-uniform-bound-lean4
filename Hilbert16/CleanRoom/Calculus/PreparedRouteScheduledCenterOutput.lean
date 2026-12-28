import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterApply
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConditioned
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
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
/-! # The visible center data used by the bounded-ratio lift -/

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


open private unit_lower from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConditioned

/-- State visibility on the whole earlier center product. The
root of the monomial will be taken only when opening this center.
The recorded powers are measured by the actual lower scalar.
Source: `05-elimination.tex:627–635,731–767`. -/
structure Output where
  graph : E.GraphRecipe
  uncut : E.NoCut
  family : ScheduledRetestFamily E
  degree : E.n ≤ n
  exponent : FlagExponent E.m
  positive : 0 < exponent
  value : ℝ
  nonzero : value ≠ 0
  limit : Tendsto (fun x => R.centerSum x / E.field.monomial exponent x) E.sourceFilter (𝓝 value)
  q : ℕ
  power : ℕ
  bound : R.ConditionedAt q (fun a => |R.centerSum (E.anchors.point a)|) power

namespace Output

variable {R} (Y₀ : R.Output)

theorem unit (hl : 0 < l) :
    Tendsto (fun x => R.centerSum x / preparedCenterRoot E.field Y₀.exponent l x ^ (2*l))
      E.sourceFilter (𝓝 Y₀.value) :=
  Y₀.limit.congr fun x => by rw [prepared_centerRoot_power _ _ hl]

theorem on_samples (hl : 0 < l) :
    Tendsto (fun a => R.centerSum (E.anchors.point a) / Fit.baseWidth E Y₀.exponent l a ^ (2*l))
      atTop (𝓝 Y₀.value) :=
  (Y₀.unit hl).comp (E.near_self.tendsto_source strictMono_id)

theorem conditioned (formation : ScheduledPreparedFormationOn source) (hl : 0 < l) :
    R.ConditionedAt Y₀.q (Fit.baseWidth E Y₀.exponent l) ((2*l+1)*Y₀.power) := by
  have pos (a : ℕ) : 0 < Fit.baseWidth E Y₀.exponent l a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  exact Y₀.bound.change (Eventually.of_forall pos) (unit_lower pos
    (Fit.small formation Y₀.uncut Y₀.positive hl) Y₀.nonzero (j := 2*l) (Y₀.on_samples hl))

theorem open_center (exactData : V.ExactData) (formation : ScheduledPreparedFormationOn source) (high : 1 < p) (hl : 0 < l) :
    ∃ c : ℝ, Nonempty (R.Fit Y₀.exponent c) := by
  let w (a : ℕ) := scheduledSamples V.ambient.endpoint V.widthSlot (R.clock a)
  obtain ⟨K, hK, bound⟩ := exactData.power
  have pay : ∀ᶠ a in atTop, |w a| ^ (2*l) ≤ K * |R.centerSum (E.anchors.point a)| := by
    refine Eventually.of_forall fun a => ?_
    have eq : |w a| = V.width.value (R.clock a) := (V.ambient_width _).symm.trans (exactData.width_eq _).symm
    rw [eq, R.center_sum_hit]
    exact bound (R.clock a)
  obtain ⟨t, c, ht, lim⟩ := scheduled_center_ratio (Fit.baseWidth E Y₀.exponent l) w _
    (2*l) (by omega) (fun _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) hK pay (Y₀.on_samples hl)
  exact ⟨c, R.fit formation Y₀.family Y₀.graph Y₀.uncut high hl Y₀.exponent Y₀.positive t ht c lim⟩

end Output

#print axioms Output.unit
#print axioms Output.on_samples
#print axioms Output.conditioned
#print axioms Output.open_center

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
