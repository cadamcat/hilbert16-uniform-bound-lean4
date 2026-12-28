import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibrationCharge
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterAdvance
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPastRetest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCorrectedHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExtensionCost
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledMarkPassage
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPlain
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestPrefixLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseCalibration
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
import Hilbert16.FlagSequences.ExponentTransport
import Hilbert16.Retest.PrefixSupport
/-! # An earlier equation at the independent transverse argument -/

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


namespace Passage

variable {D J : ScheduledPreparedEndpoint source} {w : Fin (E.d+1)}
    {ν : FlagExponent E.m} {r : Space E.n → ℝ} {β : Space E.m}

open private ScheduledCalibratedInput.extended from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCalibrationCharge

theorem expose (A₀ : ScheduledCalibratedInput E w ν r) (uncut : E.NoCut) :
    Passage V E A₀.result A₀.openInput.input β (extendScaleCoefficient A₀.openInput.node β) := by
  refine ⟨A₀.openInput.maps.tendsto_source A₀.openInput.strict,
    A₀.openInput.smooth.mono fun _ h => h.continuousAt, ?_, ?_⟩
  · filter_upwards [A₀.openInput.reads] with x read
    simp only [monomialValue, extendScaleCoefficient_sum, read.self_of_nhds.2.1]
  intro M paid
  obtain ⟨J, p, t, f, s, hs, retest, _, plain, map, moves, cont, _, count, keep, _⟩ := A₀.history
  obtain ⟨P, read, costs⟩ := M.retest retest uncut
  obtain ⟨Q, eq, price⟩ := P.advance (.plain plain) (costs β paid)
    (γ := extendScaleCoefficient A₀.openInput.node β)
    (ScheduledCalibratedInput.extended p.node A₀.openInput.node count keep _)
  refine ⟨Q, price, ?_⟩
  rw [eq, map]
  filter_upwards [moves.eventually read, cont] with x h smooth
  exact smooth.eventually h

/-- Each operation takes place at its own independent arguments.
The correction of the reference is followed by the new insertion,
then by preparation of the transverse variable.
Source: `05-elimination.tex:233–269,345–378,387–400`. -/
theorem prepare {Z : E.Correction} {p : ScheduledPreparedRetention Z.result D}
    {s : ℕ → ℕ} (uncut : E.NoCut)
    (whole : p.Chronological s (fun _ _ g => g.LeadingComparison))
    {j : Fin (D.d+1)} {μ : FlagExponent D.m} {u : Space D.n → ℝ}
    (A₀ : ScheduledCalibratedInput D j μ u) :
    Passage V E A₀.result (p.project ∘ A₀.openInput.input) β
      (extendScaleCoefficient A₀.openInput.node (extendScaleCoefficient p.node β)) := by
  have previous := Z.uncut uncut
  exact ((correct Z uncut).trans (current previous whole)).trans
    (expose A₀ (whole.noCut previous))

end Passage

#print axioms Passage.expose
#print axioms Passage.prepare

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
