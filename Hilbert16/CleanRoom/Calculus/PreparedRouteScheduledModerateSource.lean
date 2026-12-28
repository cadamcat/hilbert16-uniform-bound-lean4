import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledModerateLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceBalls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceModerate
import Hilbert16.CleanRoom.Calculus.RetestSeries
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.FlagModerate
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # From denominator bounds on the selected line to the independent product -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

theorem scheduled_source_of_retained
    (p : ScheduledPreparedRetention E D) (uncut : D.NoCut)
    {t : ℕ → ℕ} (samples : p.ExactSamples t)
    {γ : Space E.m} {ν : FlagExponent D.m} {N : ℕ}
    (bounds : ∀ᶠ a in atTop,
      let w := D.field.monomial ν (D.anchors.point a)
      let y := E.field.monomial (exponentOfCoordinates E.m (-γ)) (E.anchors.point (t a))
      w ^ N ≤ y ∧ w ^ N ≤ y⁻¹) :
    D.SourceModerate (-(extendScaleCoefficient p.node γ)) (exponentCoordinates D.m ν) := by
  have near : D.NearSamples id D.anchors.point :=
    fun _ pos => Eventually.of_forall fun _ => ⟨mem_ball_self pos, fun _ => rfl⟩
  apply near.source_moderate strictMono_id uncut
  refine ⟨N, ?_⟩
  filter_upwards [bounds] with a h
  have agreement := (samples.read a).monomial (exponentOfCoordinates E.m γ)
  rw [samples.hit, raiseExponent, exponentCoordinates_ofCoordinates] at agreement
  have eq : Factors.exponential (-(extendScaleCoefficient p.node γ)) (D.field.scale (D.anchors.point a)) =
      E.field.monomial (exponentOfCoordinates E.m (-γ)) (E.anchors.point (t a)) := by
    rw [Factors.exponential_neg]
    simp only [RealPacketField.monomial, exponentCoordinates_ofCoordinates] at agreement ⊢
    unfold Factors.exponential
    rw [agreement]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg, Real.exp_neg, inv_inv]
  change let y := Factors.exponential (-(extendScaleCoefficient p.node γ)) (D.field.scale (D.anchors.point a))
         D.field.monomial ν (D.anchors.point a) ^ N ≤ y ∧ D.field.monomial ν (D.anchors.point a) ^ N ≤ y⁻¹
  rw [eq]
  exact h

theorem scheduled_order_of_extension {m M : ℕ} (e : Fin m ↪o Fin M) (γ : Space m)
    (neg : exponentOfCoordinates M (extendScaleCoefficient e γ) < 0) :
    exponentOfCoordinates m γ < 0 := by
  apply (raiseExponent_strictMono e).lt_iff_lt.mp
  change raiseExponent e _ < raiseExponentAdd e 0
  rwa [map_zero, raiseExponent, exponentCoordinates_ofCoordinates]

#print axioms scheduled_source_of_retained
#print axioms scheduled_order_of_extension

end Hilbert16.CleanRoom.Route
