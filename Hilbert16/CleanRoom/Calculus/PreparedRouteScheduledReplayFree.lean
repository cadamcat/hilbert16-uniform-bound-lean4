import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatch
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledBatchGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledGraphRecipe
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayCompletion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPair
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayReadout
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplaySpan
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRootMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSuffixMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorAlignment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorExecution
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLeaves
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTaylorLineAfter
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The free coordinates of the completed replay -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.Retest Hilbert16.FlagSequences

private theorem fixed_free_nodes {m n k l : ℕ} {F : FlagSignature m k} {G : FlagSignature n l}
    (scale : m = n) (count : k = l) (same : HEq F G)
    (node : Fin m ↪o Fin n) (free : Fin k ↪ Fin l) (keep : ∀ i, (node i).val = i.val)
    (links : ∀ i, node (F.freeNode i) = G.freeNode (free i)) (i : Fin k) :
    (free i).val = i.val := by
  subst n l
  obtain rfl := eq_of_heq same
  have eq := links i
  have hi : node (F.freeNode i) = F.freeNode i := Fin.ext (keep _)
  exact congrArg Fin.val (F.freeNode.injective (eq.symm.trans hi))

/-- The suffix of the center calculation preserves each independent
free entry with its original index. This includes earlier promotions
whose records are among these coordinates.
Source: `05-elimination.tex:233–245,254–269,319–337`. -/
theorem scheduled_suffix_free {p : ScheduledPreparedPosition source (E.n+E.k)}
    (hp : p ∈ E.path) :
    E.k = p.before.k ∧ ∀ x ∈ E.field.core.realDomain, ∀ (i : Fin E.k) (j : Fin p.before.k), i.val = j.val →
      p.input x (Fin.natAdd p.before.n j) = x (Fin.natAdd E.n i) := by
  obtain ⟨M, maps, keep, _, start, _⟩ := E.chain.suffix_map p hp
  have eq := p.before.chain.initial_signature
  rw [start] at eq
  have common := E.chain.initial_signature
  have count := eq.2.1.symm.trans common.2.1
  have fixed := fixed_free_nodes (eq.1.symm.trans common.1) count
    (eq.2.2.1.symm.trans common.2.2.1) M.oldNode M.oldFree keep M.free_node
  refine ⟨count.symm, ?_⟩
  intro x hx i j same
  have h : M.oldFree j = i := Fin.ext ((fixed j).trans same.symm)
  rw [← maps, M.free_input x hx, h]

private theorem free_indices {i j a b : ℕ} {f : Fin i ↪o Fin a} {g : Fin j ↪o Fin b}
    (left : i = j) (right : a = b) (same : HEq f g)
    (k : Fin i) (l : Fin j) (eq : k.val = l.val) :
    (f k).val = (g l).val := by
  subst j b
  obtain rfl := eq_of_heq same
  obtain rfl := Fin.ext eq
  rfl

namespace ScheduledTaylorExecution

variable {U : ScheduledPreparedEndpoint source} {used : ∀ l : ℕ, Set (Space l)}
  {ν : FlagExponent D.m} {r : Space D.n → ℝ} {w : Fin (D.d + 1)}
  {L : ScheduledTaylorLeaves U D ν (used U.m)}
  {axis : Fin D.n} {extra : ℕ} [Finite ↥(used U.m)]
  {A₀ : ScheduledTaylorLine L axis extra}
  {old : Space (E.n+E.k) → Space (U.n+U.k)} {s : ℕ → ℕ} {requested : ℕ}
  (X : ScheduledTaylorExecution (used := used) (E := E) A₀ w r old s requested)

theorem matched_free (count : E.k = U.k) (i : Fin E.k) (j : Fin U.k) (eq : i.val = j.val) :
    X.final.free i = X.complete.oldFree (A₀.free j) := by
  apply Fin.ext
  have keep := free_indices count X.span.count X.span.free i j eq
  exact keep.trans ((A₀.free_val X.batch X.graph j).trans (X.free _).symm)

#print axioms matched_free

end ScheduledTaylorExecution

#print axioms scheduled_suffix_free

end Hilbert16.CleanRoom.Route
