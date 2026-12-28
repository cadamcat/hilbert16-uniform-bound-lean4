import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterAdvanceReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRepresents
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterUnitExit
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalStep
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotCarry
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotDirection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotExtension
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotProduct
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotTurn
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedProducts
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
/-! # Entering the normalized chart before a first-order substitution -/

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

variable {Tag' : Type} {m' k' n' d' : ℕ} {F' : FlagSignature m' k'} {free' : Fin k₀ ↪o Fin k'}
    {b' : Space n'} {u' : Space 1}
    {Y' : Fin (d'+1) → RealPacketField Tag' F' (n'+1) (Fin.append b' u')}
    {B' : PacketRegimeWitness (Y' 0).core} {H' : ScheduledPreparedChain source free' Y' B'}
    {i' : Fin (d'+1)} {p' l' : ℕ} {C' : ScheduledEvenCenter H' i' p' l'} {V' : C'.VisibleCall}


open ScheduledEvenCenter.VisibleCall.Past

variable {P₀ : V'.Past H.endpoint} {q N : ℕ} (S : Rows V' q)

theorem enter_ready (uncut : H.endpoint.NoCut) {ρ : ℕ → ℝ} (old : P₀.Ready S ρ N)
    {a : ℕ} (price : ∀ᶠ j in atTop, ρ j ^ a ≤ G.factor j) :
    ∃ Q : V'.Past U.chain.endpoint, Q.clock = P₀.clock ∘ U.clock ∧
      Q.mark.input = P₀.mark.input ∘ U.input ∧ Q.Ready S (ρ ∘ U.clock) N := by
  obtain ⟨β, K, paid, low⟩ := old.1
  obtain ⟨M, γ, d, eq, cost, bound⟩ := U.store_cost P₀.mark uncut paid low price
  obtain ⟨X, L, _, h⟩ := old.2
  have pos := U.strict.tendsto_atTop.eventually (h.mono fun _ hr => hr.1)
  have turn := U.affine_step.rescale (σ := ρ ∘ U.clock) (J := 0) pos
    (Eventually.of_forall fun _ => (pow_zero _).le)
  have step := P₀.advance_ready S old turn U.index M cost bound eq
  simp only [Nat.zero_mul, Nat.zero_add] at step
  exact step

theorem scalar_entry (uncut : H.endpoint.NoCut) (rep : P₀.Represents i)
    (Q : V'.Past U.chain.endpoint) (line : Q.mark.input = P₀.mark.input ∘ U.input) :
    ∀ᶠ x in U.chain.endpoint.sourceFilter,
      Q.centerSum x = U.chain.endpoint.field.monomial G.exponent x *
        (U.chain.endpoint.slots (Fin.last (d+1))).value x := by
  filter_upwards [(U.input_moves uncut).eventually rep, (U.uncut uncut).source_inside]
    with x h hx
  have same : Q.centerSum x = P₀.centerSum (U.input x) := by
    unfold ScheduledEvenCenter.VisibleCall.Past.centerSum
    rw [line]
    rfl
  have pos : 0 < (Y 0).monomial G.exponent (U.input x) := Real.exp_pos _
  rw [same, ← h]
  change (Y i).value (U.input x) = (U.turn.slots 0).monomial G.exponent x *
    (U.turn.slots (Fin.last (d+1))).value x
  rw [U.normalized _ hx]
  have scale : (U.turn.slots 0).monomial G.exponent x = (Y 0).monomial G.exponent (U.input x) := by
    simp only [RealPacketField.monomial, U.scales _ hx]
  rw [scale, mul_div_cancel₀ _ pos.ne']

#print axioms enter_ready
#print axioms scalar_entry

end ScheduledDirection

end Hilbert16.CleanRoom.Route
