import Hilbert16.Blueprint.Elimination.DeferredFloor.FloorNegligible
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBelow
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBoundedQuotient
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterCall
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterPast
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCenterRequest
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEvenCenter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRequestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestSelection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedHistory
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Threshold
/-! # Leading division at the inherited numerical floor -/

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


/-- The two cases which require no new coordinate.
Source: `05-elimination.tex:687–705`. -/
def Stopped (R : V.Past E) (j : Fin (E.d+1)) :=
  (E.slots j).core.tree.array.IsZero ∨
    ∃ G : ScheduledLeading E j, FloorNegligible (alongFloor V.width R.clock R.strict) G.factor

namespace Request

variable {R} {j : Fin (E.d+1)} (h : R.Request j V.width.value)
    (formation : ScheduledPreparedFormationOn source)
    (tiny : FloorNegligible V.width (scheduledSamples V.lower V.slot))

include h formation tiny in
theorem floor_rank {bound : ℕ → Prop}
    (initial : (E.slots j).core.tree.array.IsZero ∨
      ∃ G : ScheduledLeading E j, G.germ E.b ≠ 0 ∨ ∃ r, bound r ∧ G.Order r) :
    R.Stopped j ∨ ∃ (D : ScheduledPreparedEndpoint source) (Q : V.Past D) (i : Fin (D.d+1)),
      D.n = E.n ∧ Q.Request i V.width.value ∧ ∃ (L : ScheduledLeading D i) (r : ℕ),
      bound r ∧ L.Order r ∧ Visible (alongFloor V.width Q.clock Q.strict) L.factor := by
  rcases initial with van | ⟨G, alt⟩
  · exact Or.inl (Or.inl van)
  rcases h.divide_or_stop formation tiny G with small | ⟨s, hs, Q, L, next, sees, zero, keep⟩
  · exact Or.inl (Or.inr ⟨G, small⟩)
  obtain ⟨r, hr, order⟩ := alt.resolve_left (not_not.mpr zero)
  exact Or.inr ⟨E.selectAnchors s hs, Q, j, rfl, next, L, r, hr, keep r order, sees⟩

include h formation tiny in
theorem floor_start :
    R.Stopped j ∨ ∃ (D : ScheduledPreparedEndpoint source) (Q : V.Past D) (i : Fin (D.d+1)),
      D.n = E.n ∧ Q.Request i V.width.value ∧ ∃ (L : ScheduledLeading D i) (r : ℕ),
      L.Order r ∧ Visible (alongFloor V.width Q.clock Q.strict) L.factor := by
  have initial : (E.slots j).core.tree.array.IsZero ∨
      ∃ G : ScheduledLeading E j, G.germ E.b ≠ 0 ∨ ∃ r, True ∧ G.Order r := by
    by_cases zero : (E.slots j).core.tree.array.IsZero
    · exact Or.inl zero
    obtain ⟨G⟩ := ScheduledLeading.of_active formation zero
    exact Or.inr ⟨G, by simpa only [true_and] using G.alternatives⟩
  rcases h.floor_rank formation tiny (bound := fun _ => True) initial with done | ⟨D,Q,i,size,task,L,r,_,ord,vis⟩
  · exact Or.inl done
  exact Or.inr ⟨D, Q, i, size, task, L, r, ord, vis⟩

include h formation tiny in
theorem floor_reduced {rank : ℕ} (low : ScheduledBelow E j rank) :
    R.Stopped j ∨ ∃ (D : ScheduledPreparedEndpoint source) (Q : V.Past D) (i : Fin (D.d+1)),
      D.n = E.n ∧ Q.Request i V.width.value ∧ ∃ (L : ScheduledLeading D i) (r : ℕ),
      r < rank ∧ L.Order r ∧ Visible (alongFloor V.width Q.clock Q.strict) L.factor :=
  h.floor_rank formation tiny (bound := fun r => r < rank) low

end Request

#print axioms Request.floor_rank
#print axioms Request.floor_start
#print axioms Request.floor_reduced

end Hilbert16.CleanRoom.Route.ScheduledEvenCenter.VisibleCall.Past
