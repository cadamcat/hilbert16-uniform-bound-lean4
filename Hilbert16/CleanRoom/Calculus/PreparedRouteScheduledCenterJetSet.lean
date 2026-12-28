import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterFrontGerm
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterLineJets
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSides
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayFiberCurve
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayHeldEquation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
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
import Hilbert16.Retest.PrefixSupport
/-! # A common product for the fitted directional jets -/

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



variable (j : Fin D.n) (a : Fin L.result.n)

/-- The selected line uses the free inputs of its own base
point throughout. Its width and penultimate derivative are
identified on a neighborhood of the line origin.
Source: `05-elimination.tex:319–337,345–352,765–802`. -/
structure LineData (c : ℝ) (x : Space (L.result.n+L.result.k)) : Prop where
  inside : x ∈ L.result.field.core.realDomain
  smooth : AnalyticAt ℝ (upperLine (R := R) L a x) 0
  equation : L.front j a x =ᶠ[𝓝 0] fun t =>
    D.field.monomial ν (L.held j a x t) * (c + x (Fin.castAdd L.result.k a) + t)
  width : (D.field.monomial ν ∘ L.held j a x) =ᶠ[𝓝 0]
    (monomialValue L.result.field L.pair.width ∘ L.lineAt a x)
  transverse :
    ambientJet (List.replicate (p-1) (Fin.castAdd k (Fin.last n))) (Y i).value ∘ upperLine (R := R) L a x
      =ᶠ[𝓝 0] L.front j a x
  sides : ∀ q, 0 < q → q ≤ order →
    let v := iteratedDeriv q (upperLine (R := R) L a x) 0
    let ξ := Fin.castAdd k (Fin.last n)
    ‖v - v ξ • (Pi.single ξ 1 : Space (n+1+k))‖ ≤ monomialValue L.result.field L.pair.width x ^ target

theorem line_data (uncut : R.position.before.NoCut)
    {μ : FlagExponent R.position.before.m} (eq : ν = raiseExponent X.node μ)
    (one : extra = 1) (first : j.val = 0) (align : j.val = a.val)
    {c : ℝ} (ratio : ∀ t, r t = c + t j) :
    ∀ᶠ x in L.result.sourceFilter, LineData (R := R) L j a c x := by
  have early : j.val < extra := by omega
  filter_upwards [L.pair.uncut.source_inside, upper_smooth (R := R) L a,
    L.held_equation j a uncut R.transverse eq early align ratio,
    upper_width (R := R) L j a uncut eq early, upper_front (R := R) L j a early,
    upper_jets (R := R) L j a one first align] with x hx smooth equation width trans jets
  exact ⟨hx, smooth, equation, width, trans, jets⟩

#print axioms line_data

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
