import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterApply
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConfiguration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterNormalized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRealized
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReduced
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterThickness
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioTransfer
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayAmplitude
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessOpening
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.RetainedOrder
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The reduced field after the bounded-ratio substitution -/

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


namespace Fit

variable {R} {ν : FlagExponent E.m} {c : ℝ} (U : R.Fit ν c) (O : U.Opening)
  (J : ScheduledCalibratedInput O.retest.result (O.retest.paired.slot (R.paired.slot V.widthSlot))
    (raiseExponent O.retest.paired.node (scheduledWidthExponent U.node ν l)) (fun x => c + x O.axis))
  (ok : E.NoCut) {q N order t : ℕ} {W : Lower E R.position q}

set_option maxHeartbeats 1500000 in
/-- The order drops on the actual completed chart. The
calibrated equation, the original center and the quotient are
evaluated on the same sequence of inputs.
Source: `05-elimination.tex:737–767,777–816`. -/
theorem smaller (K : (U.independent O J ok).Realized W N order t)
    (formation : ScheduledPreparedFormationOn source) (uncut : H.endpoint.NoCut)
    (high : 1 < p) (large : p < (4*N+4+t)+4*N) (requested : p-1 ≤ order)
    (multiple : ∀ j, 1 ≤ j → j ≤ p → j ∣ l) (hl : 0 < l)
    {g : Space (n+1) → ℝ} (an : AnalyticAt ℝ g (Fin.append b u))
    (coeff : ∀ side, ((Y i).core.tree.array side).coeff 0 = realCoefficientGerm g an)
    (top : iteratedFDeriv ℝ p g (Fin.append b u) (fun _ => Pi.single (Fin.last n) 1) ≠ 0)
    {v : ℝ} (nz : v ≠ 0)
    (unit : Tendsto (fun x => R.centerSum x / preparedCenterRoot E.field ν l x ^ (2*l))
      E.sourceFilter (𝓝 v)) :
    Nonempty K.Reduced := by
  let A₀ := U.independent O J ok
  have one : 0 + (A₀.input.n - R.position.before.n) = 1 := by
    change 0 + (O.retest.result.n - R.position.before.n) = 1
    have size : O.retest.result.n = 1 + R.position.before.n := O.size
    omega
  have eq : A₀.width = raiseExponent A₀.paired.node (scheduledWidthExponent U.node ν l) := rfl
  let j := J.openInput.indexEquiv O.axis
  have first : j.val = 0 := (J.openInput.index_same _).trans O.first
  have formed := U.normalized O J ok K.replay K.correction formation uncut high large multiple hl an coeff top unit
  exact K.reduced formation (fun _ => Real.rpow_pos_of_pos (Real.exp_pos _) _) high multiple hl nz
    (unit.comp (E.near_self.tendsto_source strictMono_id)) large requested one eq j first
    (c := c) (fun _ => rfl) formed

end Fit

#print axioms Fit.smaller

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
