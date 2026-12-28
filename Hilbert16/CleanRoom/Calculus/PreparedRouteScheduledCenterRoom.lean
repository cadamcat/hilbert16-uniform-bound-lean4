import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalDerivative
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAmbientWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledExactDispatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRoomIn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Square
/-! # The common free inputs of the center and the transverse graph -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.PacketFormula
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ k₀ n₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {b : Space n} {u : Space 1}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d + 1)} {p l : ℕ} {C : ScheduledEvenCenter H i p l}

namespace ScheduledEvenCenter.VisibleCall

variable (V : C.VisibleCall)

theorem lower_uncut (uncut : H.endpoint.NoCut) : V.lower.NoCut := by
  simp only [lower, ScheduledDerivativeSection.history, ScheduledDerivativeSection.ambient,
    ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨⟨⟨⟨uncut, True.intro⟩, True.intro⟩, True.intro⟩, True.intro⟩

theorem ambient_uncut (uncut : H.endpoint.NoCut) : V.ambient.endpoint.NoCut := by
  simp only [ambient, ScheduledDerivativeSection.ambient,
    ScheduledPreparedEndpoint.NoCut, ScheduledPreparedEndpoint.path,
    ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path, ScheduledPreparedPosition.allSteps_append]
  exact ⟨⟨⟨uncut, True.intro⟩, True.intro⟩, True.intro⟩

#print axioms lower_uncut
#print axioms ambient_uncut

end ScheduledEvenCenter.VisibleCall

/-- On the selected clock used for the visible lower call, both
the center and its ambient derivative calculation retain a source
radius in the inserted inputs, independent of the width.
Source: `05-elimination.tex:96–98,439–477,649–673,737–748`. -/
theorem ScheduledExactVisibleCenter.rooms {a : Space (n+1)}
    {Z : Fin (d + 1) → RealPacketField Tag F (n + 1) a}
    {D : PacketRegimeWitness (Z 0).core} {J : ScheduledPreparedChain source free Z D}
    (W : ScheduledExactVisibleCenter J p) (uncut : J.endpoint.NoCut) (ρ : ℕ → ℝ) :
    let E := W.call.lower
    let L := W.call.ambient.endpoint
    RoomIn E.anchors.point ρ 0 (frozenSlice E.oldFree E.anchors.point) E.field.core.realDomain ∧
    RoomIn L.anchors.point ρ 0 (frozenSlice L.oldFree L.anchors.point) L.field.core.realDomain :=
  ⟨(W.call.lower_uncut (W.uncut uncut)).room ρ, (W.call.ambient_uncut (W.uncut uncut)).room ρ⟩

#print axioms ScheduledExactVisibleCenter.rooms

end Hilbert16.CleanRoom.Route
