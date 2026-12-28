import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterApply
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredDemand
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredResponse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDeferredTerminal
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFloorOrder
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRealizedMonomial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
import Hilbert16.Retest.PrefixSupport
/-! # The fixed thickness power of an inherited numerical floor -/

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

/-- The order on the lower chart is the one read at the same
earlier independent stage. The input monomial is kept separate
from the chosen thickness power.
Source: `05-elimination.tex:870–898,984–1016`. -/
structure Width (J : Records I R) (μ : FlagExponent I.position.before.m) where
  ν : FlagExponent E.m
  positive : 0 < ν
  read : ∀ x ∈ E.field.core.realDomain, E.field.monomial ν x =
    R.position.before.field.monomial (raiseExponent J.g.node μ) (R.position.input x)
  limit : Tendsto (fun b => E.field.monomial ν (E.anchors.point b) / J.ρ b) atTop (𝓝 1)

namespace Width

variable {J} {μ : FlagExponent I.position.before.m} (W : J.Width μ) (M : ℕ)

def exponent := (2*l) • ((M+1) • W.ν)

theorem strict (hl : 0 < l) : 0 < W.exponent M := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show 2*l ≠ 0 by omega)
  unfold exponent
  rw [hj]
  exact scheduled_positive_power (D := E) (scheduled_positive_power (D := E) W.positive M) j

theorem root (hl : 0 < l) (x : Space (E.n+E.k)) :
    preparedCenterRoot E.field (W.exponent M) l x = E.field.monomial W.ν x ^ (M+1) := by
  have pos : 0 < E.field.monomial W.ν x := Real.exp_pos _
  have actual : 0 < preparedCenterRoot E.field (W.exponent M) l x :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  apply le_antisymm
  · apply le_of_pow_le_pow_left₀ (show 2*l ≠ 0 by omega) (pow_pos pos _).le
    rw [prepared_centerRoot_power _ _ hl, exponent, scheduled_monomial_power, scheduled_monomial_power]
  · apply le_of_pow_le_pow_left₀ (show 2*l ≠ 0 by omega) actual.le
    rw [prepared_centerRoot_power _ _ hl, exponent, scheduled_monomial_power, scheduled_monomial_power]

theorem scale (hl : 0 < l) :
    Tendsto (fun a => Fit.baseWidth E (W.exponent M) l a / J.ρ a ^ (M+1)) atTop (𝓝 1) := by
  have h := W.limit.pow (M+1)
  rw [one_pow] at h
  exact h.congr fun a => by rw [Fit.baseWidth, W.root M hl, div_pow]

theorem lower : ∀ᶠ a in atTop, V.width.value (R.clock a) ^ 2 ≤ E.field.monomial W.ν (E.anchors.point a) := by
  refine scheduled_floor_lower (δ := V.width.value ∘ R.clock) (fun _ => V.width.positive _)
    (V.width.tends_zero.comp R.strict.tendsto_atTop) D.positive ?_
  rw [J.clock]
  exact W.limit

theorem moderate (hl : 0 < l) : ∀ᶠ a in atTop, V.width.value (R.clock a) ^ (2*(M+1)) ≤
    Fit.baseWidth E (W.exponent M) l a := by
  filter_upwards [W.lower] with a on
  rw [Fit.baseWidth, W.root M hl, pow_mul]
  exact pow_le_pow_left₀ (sq_nonneg _) on _

theorem small_input (hl : 0 < l) (tiny : FloorNegligible V.width V.line.transverse) :
    Tendsto (fun a => scheduledSamples V.ambient.endpoint V.widthSlot (R.clock a) /
      Fit.baseWidth E (W.exponent M) l a) atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (V.width.tends_zero.comp R.strict.tendsto_atTop)
  filter_upwards [R.strict.tendsto_atTop.eventually (tiny (2*(M+1)+1)), W.moderate M hl] with a low le
  have pos : 0 < Fit.baseWidth E (W.exponent M) l a := Real.rpow_pos_of_pos (Real.exp_pos _) _
  have eq : |scheduledSamples V.ambient.endpoint V.widthSlot (R.clock a)| =
      |V.line.transverse (R.clock a)| := (V.ambient_width _).symm
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, eq, abs_of_pos pos, div_le_iff₀ pos]
  rw [Real.norm_eq_abs, pow_succ'] at low
  exact low.trans (mul_le_mul_of_nonneg_left le (V.width.positive _).le)

end Width

end Terminal.Records

#print axioms Terminal.Records.Width.strict
#print axioms Terminal.Records.Width.root
#print axioms Terminal.Records.Width.scale
#print axioms Terminal.Records.Width.lower
#print axioms Terminal.Records.Width.moderate
#print axioms Terminal.Records.Width.small_input

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
