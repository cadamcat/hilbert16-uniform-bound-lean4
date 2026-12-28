import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNumericalCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotModes
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # The lower numerical call at a chosen direction -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route


open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.FlagSequences
open Hilbert16.CleanRoom.PacketFormula Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T Tag : Type} {m₀ n₀ k₀ m n k d : ℕ} {F₀ : FlagSignature m₀ k₀} {F : FlagSignature m k}
  {b₀ : Space n₀} {b : Space (n + 1)} {P : RealPacketField T F₀ n₀ b₀}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A} {free : Fin k₀ ↪o Fin k}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + 1) b} {B : PacketRegimeWitness (Y 0).core}


open Hilbert16.Retest Hilbert16.EliminationCharts

variable {H : ScheduledPreparedChain source free Y B}
  {i : Fin (d+1)} {G : ScheduledLeading H.endpoint i} {p : ℕ}

namespace ScheduledDirection

variable (U : ScheduledDirection G p)


open scoped Topology

/-- The selected transverse width, center, and numerical alternatives
after normalizing the original slot. Source: `05-elimination.tex:687–724,731–759`. -/
structure Center (U : ScheduledDirection G p) (δ : NumericalWidth) where
  high : 1 < p
  sum : ScheduledEvenCenter U.chain (Fin.last (d+1)) p p.factorial
  call : sum.VisibleCall
  choice :
    (call.TransverseFloor ∧ Visible (alongFloor (alongFloor δ U.clock U.strict)
      call.line.clock call.line.strict) call.line.transverse) ∨
    (call.width.value = (alongFloor δ U.clock U.strict).value ∘ call.line.clock ∧
      FloorNegligible call.width call.line.transverse)
  modes : Visible call.width (scheduledSamples call.lower call.slot) ∨
    FloorNegligible call.width (scheduledSamples call.lower call.slot)

theorem center (laws : ScheduledPreparedRouteLaws source) (high : 1 < p) (δ : NumericalWidth) :
    Nonempty (U.Center δ) := by
  have previous := U.lower (p-1) (by omega)
  obtain ⟨sum⟩ := laws.even_center U.chain (Fin.last (d+1)) p p.factorial high
    U.analytic U.coefficient previous U.top
  obtain ⟨call, choice, modes⟩ := sum.numerical_call (alongFloor δ U.clock U.strict)
    U.analytic U.coefficient previous U.top
  exact ⟨⟨high, sum, call, choice, modes⟩⟩

namespace Center

variable {U} {δ : NumericalWidth} (C : U.Center δ)

theorem lower_data (graph : H.endpoint.GraphRecipe) (uncut : H.endpoint.NoCut)
    (family : ScheduledRetestFamily H.endpoint) :
    C.call.lower.n = n ∧ C.call.lower.GraphRecipe ∧ C.call.lower.NoCut ∧
      ScheduledRetestFamily C.call.lower ∧
      (∀ a, 0 ≤ scheduledSamples C.call.lower C.call.slot a) ∧
      Tendsto (scheduledSamples C.call.lower C.call.slot) atTop (𝓝 0) := by
  obtain ⟨nonnegative, tends⟩ := C.sum.nonnegative_tends_zero
    (fun _ pos le => Nat.dvd_factorial pos le) (Nat.factorial_pos p) U.analytic U.coefficient U.lower
  exact ⟨rfl, C.call.lower_graph (U.graph graph), C.call.lower_uncut (U.uncut uncut),
    family.of_initial (C.call.lower_initial.trans U.initial),
    fun a => nonnegative (C.call.selected a), tends.comp C.call.strict.tendsto_atTop⟩

end Center

#print axioms center
#print axioms Center.lower_data

end ScheduledDirection

end Hilbert16.CleanRoom.Route
