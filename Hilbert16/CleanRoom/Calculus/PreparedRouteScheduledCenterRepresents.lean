import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteDirectionalCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterMark
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPhysicalRows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterReady
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterSumBound
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledDerivativeSection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledNearSamples
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLower
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayLowerBounds
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSectionHits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleActive
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleExits
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFormation
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceSequences
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixBalls
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedStores
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.DerivativeCenter
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PacketFormula
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Root
/-! # The parent scalar through selection of a completed chart -/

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


/-- The selected scalar on the working chart is the even sum
at the marked earlier equation. The identity holds on the
independent product, including variation of later inputs.
Source: `05-elimination.tex:233–269,737–767,790–816`. -/
def Represents (R : V.Past E) (j : Fin (E.d+1)) :=
  ∀ᶠ x in E.sourceFilter, (E.slots j).value x = R.centerSum x

variable {D : ScheduledPreparedEndpoint source} {R} {j : Fin (E.d+1)}

theorem Represents.samples (h : R.Represents j) :
    ∀ᶠ a in atTop, scheduledSamples E j a = scheduledSamples V.lower V.slot (R.clock a) :=
  ((E.near_self.tendsto_source strictMono_id).eventually h).mono fun a ha =>
    ha.trans (R.center_sum_hit a)

theorem Represents.comp (h : R.Represents j) (Q : V.Past D)
    {f : Space (D.n+D.k) → Space (E.n+E.k)} (moves : Tendsto f D.sourceFilter E.sourceFilter)
    (read : ∀ᶠ x in D.sourceFilter, Q.mark.input x = R.mark.input (f x))
    {a : Fin (D.d+1)} (slot : ∀ᶠ x in D.sourceFilter, (D.slots a).value x = (E.slots j).value (f x)) :
    Q.Represents a := by
  filter_upwards [moves.eventually h, read, slot] with x hx hit eq
  rw [eq, hx, centerSum, centerSum, hit]

variable {q : ℕ} {S : Rows V q} {ρ σ : ℕ → ℝ} {N : ℕ}

theorem Ready.congr (ready : R.Ready S ρ N) (eq : ρ =ᶠ[atTop] σ) : R.Ready S σ N := by
  obtain ⟨⟨β, K, cost, cap⟩, X, L, hL, limit⟩ := ready
  refine ⟨⟨β, K, cost, ?_⟩, X, L, hL, ?_⟩
  · filter_upwards [eq, cap] with j h le
    rwa [← h]
  · filter_upwards [eq, limit] with j h on
    rwa [← h]

theorem selected_moves (D : ScheduledPreparedEndpoint source) (uncut : D.NoCut)
    (s : ℕ → ℕ) (hs : StrictMono s) :
    (D.selectAnchors s hs).NoCut ∧
      Tendsto id (D.selectAnchors s hs).sourceFilter D.sourceFilter := by
  have good : (D.selectAnchors s hs).NoCut := by
    simp only [ScheduledPreparedEndpoint.selectAnchors, ScheduledPreparedEndpoint.NoCut,
      ScheduledPreparedEndpoint.path, ScheduledPreparedChain.endpoint, ScheduledPreparedChain.path,
      ScheduledPreparedPosition.allSteps_append]
    exact ⟨uncut, True.intro⟩
  let p : ScheduledPreparedPosition source (D.n+D.k) := ⟨D, .select, id, s, hs⟩
  have mem : p ∈ (D.selectAnchors s hs).path :=
    List.mem_append_right _ (List.mem_singleton_self _)
  exact ⟨good, ((D.selectAnchors s hs).chain.suffix_balls good p mem).tendsto_source hs⟩

#print axioms Represents.samples
#print axioms Represents.comp
#print axioms Ready.congr
#print axioms selected_moves

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
