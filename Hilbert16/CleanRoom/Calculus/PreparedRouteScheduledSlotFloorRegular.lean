import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotSimple
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledThicknessExit
/-! # The regular exit in the deferred direction step -/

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

variable {P₀ : V'.Past H.endpoint}

include U in
set_option maxHeartbeats 1300000 in
/-- Normalize a visible leading monomial before realizing
the numerical floor. A regular derivative allows the entire
remaining change to be a thickness graph.
Source: `05-elimination.tex:636–658,687–729`. -/
theorem simple_floor (laws : ScheduledPreparedRouteLaws source) (all : ScheduledRebaseFamilies source)
    (task : P₀.Request i V'.width.value) (simple : p = 1)
    (tiny : FloorNegligible V'.width (scheduledSamples V'.lower V'.slot))
    (leading : Visible (alongFloor V'.width P₀.clock P₀.strict) G.factor) :
    ∃ T₀ : Terminal V', T₀.Deferred := by
  obtain ⟨reg, small⟩ := U.first_negligible simple leading (task.negligible tiny)
  obtain ⟨a, _, cap⟩ := leading
  have lead : ∀ᶠ j in atTop, (V'.width.value ∘ P₀.clock) j ^ a ≤ G.factor j := by
    filter_upwards [cap] with j h
    exact h.trans_eq (abs_of_pos (show 0 < G.factor j from Real.exp_pos _))
  obtain ⟨q, S, N, ready⟩ := task.ready
  obtain ⟨Q, clock, read, bound⟩ := U.enter_ready S task.uncut ready lead
  have good := U.uncut task.uncut
  have graph := U.graph task.graph
  have rep : Q.Represents i.castSucc := by
    apply task.represents.comp Q (U.input_moves task.uncut)
    · exact Eventually.of_forall fun x => congrFun read x
    · exact good.source_inside.mono fun x hx => U.original_slot i x hx
  have next : Q.Request i.castSucc V'.width.value :=
    ⟨graph, good, task.family.of_initial U.initial, task.degree, task.size, rep, task.tends,
      q, S, N, by rw [clock]; exact bound⟩
  refine ⟨_, next.regular laws all reg ?_ ?_⟩
  · intro K
    filter_upwards [small K] with j h
    change _ ≤ V'.width.value (Q.clock j) ^ K
    rw [clock]
    exact h
  · have le : ∀ᶠ x in U.chain.endpoint.sourceFilter,
        |U.chain.endpoint.field.monomial G.exponent x| ≤ 1 :=
      good.source_test fun W => monomial_eventually_le U.chain.endpoint.field W G.nonnegative
    filter_upwards [U.scalar_entry task.uncut task.represents Q read, le] with x eq low
    rw [eq, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) low

end ScheduledDirection

end Hilbert16.CleanRoom.Route
