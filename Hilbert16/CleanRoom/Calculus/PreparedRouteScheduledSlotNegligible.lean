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
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConditioned
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterVisibleCosts
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestZero
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotModes
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledVisibleCosts
import Hilbert16.CleanRoom.Calculus.PreparedRouteVisibleCenterScales
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # The only possible floors when the lower sum is negligible -/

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

open private PreparedCenterLine.signed_ratio_selection from Hilbert16.CleanRoom.Calculus.PreparedRouteCenterNumerical
open private ScheduledEvenCenter.VisibleCall.Past.unit_lower from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterConditioned

namespace Center

variable {U} {δ : NumericalWidth} (C : U.Center δ)

def parent := alongFloor (alongFloor δ U.clock U.strict) C.call.line.clock C.call.line.strict

def physicalValues (j : ℕ) :=
  scheduledSamples U.chain.endpoint (Fin.last (d+1)) (C.call.line.clock j)

theorem physical_values (j : ℕ) : C.physicalValues j = G.normalized (U.clock (C.call.line.clock j)) :=
  U.normalized_samples _

theorem transverse_floor (sees : Visible δ G.normalized)
    (tiny : FloorNegligible C.call.width (scheduledSamples C.call.lower C.call.slot)) :
    C.call.TransverseFloor ∧ Visible C.parent C.call.line.transverse := by
  rcases C.choice with left | ⟨eq, negligible⟩
  · exact left
  have small : PreparedNumericallyNegligible C.call.width C.call.line.transverse := by
    intro K
    simpa only [Real.norm_eq_abs] using negligible K
  have bound : PreparedNumericallyNegligible C.call.width (C.sum.samples ∘ C.call.selected) := by
    intro K
    refine (tiny K).mono fun _ h => ?_
    rw [Real.norm_eq_abs] at h
    exact h
  have absent := prepared_center_not_visible_of_negligible C.call.line C.high
    (fun _ pos le => Nat.dvd_factorial pos le) (Nat.factorial_pos p) C.call.width small bound
  apply False.elim
  apply absent
  obtain ⟨K, hK, limit⟩ := (sees.reindex U.clock U.strict).reindex C.call.line.clock C.call.line.strict
  refine ⟨K, hK, ?_⟩
  filter_upwards [limit] with j h
  rw [eq]
  exact h.trans_eq (congrArg (fun r : ℝ => |r|) (C.physical_values j).symm)

/-- When the lower sum is smaller than every transverse power,
the leading Taylor term is a unit on a selected sign sequence.
Source: `05-elimination.tex:836–868`. -/
theorem transverse_unit (floor : C.call.TransverseFloor)
    (tiny : FloorNegligible C.call.width (scheduledSamples C.call.lower C.call.slot)) :
    ∃ (s : ℕ → ℕ) (_ : StrictMono s) (v : ℝ), v ≠ 0 ∧
      Tendsto (fun j => C.physicalValues (s j) / C.call.width.value (s j) ^ p) atTop (𝓝 v) := by
  have nz (a) : C.call.line.transverse a ≠ 0 :=
    abs_pos.mp ((C.call.width.positive a).trans_eq (floor a))
  obtain ⟨s, hs, ε, hε, sign⟩ := PreparedCenterLine.signed_ratio_selection _ nz
  refine ⟨s, hs, prepared_center_negligible_transverse_limit C.call.line C.high
    (fun _ pos le => Nat.dvd_factorial pos le) (Nat.factorial_pos p)
    (alongFloor C.call.width s hs) s hs (fun j => floor (s j)) hε sign ?_⟩
  intro K
  filter_upwards [hs.tendsto_atTop.eventually (tiny K)] with j h
  rw [Real.norm_eq_abs] at h
  exact h

theorem inherited_floor (small : FloorNegligible δ G.normalized)
    (tiny : FloorNegligible C.call.width (scheduledSamples C.call.lower C.call.slot)) :
    C.call.width.value = C.parent.value ∧ FloorNegligible C.call.width C.call.line.transverse := by
  rcases C.choice with ⟨floor, sees⟩ | inherited
  · obtain ⟨s, hs, v, ne, limit⟩ := C.transverse_unit floor tiny
    let θ := alongFloor C.call.width s hs
    have high : Visible θ (C.physicalValues ∘ s) :=
      ⟨p+1, Nat.succ_pos _, ScheduledEvenCenter.VisibleCall.Past.unit_lower θ.positive θ.tends_zero
        (f := C.physicalValues ∘ s) (j := p) ne limit⟩
    have vis : Visible C.parent C.call.width.value :=
      sees.of_magnitude (Eventually.of_forall fun j => by rw [floor j, abs_abs])
    have contradiction := Visible.trans_width (θ := θ) (vis.reindex s hs) high
    apply False.elim
    apply contradiction.not_negligible
    intro K
    have late := hs.tendsto_atTop.eventually (C.call.line.strict.tendsto_atTop.eventually
      (U.strict.tendsto_atTop.eventually (small K)))
    filter_upwards [late] with j h
    rw [Function.comp_apply, C.physical_values]
    exact h
  · exact inherited

end Center

#print axioms Center.physical_values
#print axioms Center.transverse_floor
#print axioms Center.transverse_unit
#print axioms Center.inherited_floor

end ScheduledDirection

end Hilbert16.CleanRoom.Route
