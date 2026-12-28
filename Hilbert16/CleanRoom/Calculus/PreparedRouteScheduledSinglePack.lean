import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledInitial
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPrefixMotion
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRatioGraph
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleIndices
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # The source directions for a scalar replacement -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledRatioGraph

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest ContinuousLinearMap

private theorem embed_value {j l : ℕ} {a : Fin k ↪o Fin j} {b : Fin k ↪o Fin l}
    (count : j = l) (same : HEq a b) (i : Fin k) : (a i).val = (b i).val := by
  subst l
  obtain rfl := eq_of_heq same
  rfl

variable {w : Fin (D.d+1)} {ν : FlagExponent D.m} {r : Space D.n → ℝ}
  (G : ScheduledRatioGraph D w ν r)
  (p : ScheduledPreparedRetention E D) (z : Fin E.n)

private def readBack (j : Fin (D.n+D.k)) : Fin (E.n+E.k) := by
  classical
  exact if h : j ∈ range p.position then h.choose else Fin.castAdd E.k z

private theorem readBack_position (i : Fin (E.n+E.k)) :
    readBack p z (p.position i) = i := by
  have h : p.position i ∈ range p.position := ⟨i, rfl⟩
  rw [readBack, dite_eq_left h]
  exact p.position_injective h.choose_spec

private theorem readBack_other {i : Fin (D.n+D.k)} (h : i ∉ range p.position) :
    readBack p z i = Fin.castAdd E.k z := by
  rw [readBack, dite_eq_right h]

/-- Supply the last physical variation at the fresh argument
and each other variation at its old independent entry.
Source: `05-elimination.tex:103–135,710–729`. -/
def pack : Space (E.n+E.k) →L[ℝ] Space (G.result.n+G.result.k) :=
  coordinateSelector (readBack p z ∘ G.retainedIndex)

theorem pack_norm : ‖G.pack p z‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => norm_le_pi_norm v _

theorem pack_free (v : Space (E.n+E.k)) (i : Fin k) :
    G.pack p z v (Fin.natAdd G.result.n (G.result.oldFree i)) =
      v (Fin.natAdd E.n (E.oldFree i)) := by
  have start := G.result.chain.initial_signature
  rw [G.initial] at start
  have he : HEq G.result.oldFree D.oldFree := start.2.2.2.symm.trans D.chain.initial_signature.2.2.2
  have val : Fin.cast G.count (G.result.oldFree i) = D.oldFree i :=
    Fin.ext (embed_value G.count he i)
  have keep : G.retainedIndex (Fin.natAdd G.result.n (G.result.oldFree i)) =
      p.position (Fin.natAdd E.n (E.oldFree i)) := by
    rw [retainedIndex, Fin.addCases_right, val, ScheduledPreparedRetention.position,
      Fin.addCases_right, p.originalFree]
  rw [pack, coordinateSelector_apply, Function.comp_apply, keep, readBack_position]

theorem pack_retained (v : Space (E.n+E.k)) (j : Fin (G.result.n+G.result.k))
    (i : Fin (E.n+E.k)) (eq : G.retainedIndex j = p.position i) :
    G.pack p z v j = v i := by
  rw [pack, coordinateSelector_apply, Function.comp_apply, eq, readBack_position]

theorem pack_fresh (v : Space (E.n+E.k)) (j : Fin (G.result.n+G.result.k))
    (fresh : G.retainedIndex j ∉ range p.position) :
    G.pack p z v j = v (Fin.castAdd E.k z) := by
  rw [pack, coordinateSelector_apply, Function.comp_apply, readBack_other _ _ fresh]

theorem covered (pass : p.Passive) (last : z.val+1 = E.n) (i : Fin (D.n+D.k))
    (neq : i ≠ p.position (Fin.castAdd E.k z)) : i ∈ range G.retainedIndex := by
  have le : E.n ≤ D.n := by simpa using Fintype.card_le_of_embedding p.ordinary
  rw [ScheduledPreparedRetention.position, Fin.addCases_left] at neq
  exact (G.retained_range (p.ordinary z) (by rw [pass.1]; omega) _).mpr neq

theorem only_extra (balance : D.n+D.k = E.n+E.k+1)
    {ξ : Fin (D.n+D.k)} (fresh : ξ ∉ range p.position) (i : Fin (D.n+D.k))
    (new : i ∉ range p.position) : i = ξ := by
  classical
  have kept : Fintype.card {i // i ∈ range p.position} = E.n + E.k := by
    change Fintype.card (range p.position) = _
    rw [Set.card_range_of_injective p.position_injective, Fintype.card_fin]
  have one : Fintype.card {i // i ∉ range p.position} = 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, kept, balance, Nat.add_sub_cancel_left]
  obtain ⟨j, unique⟩ := Fintype.card_eq_one_iff.mp one
  exact congrArg Subtype.val ((unique ⟨i, new⟩).trans (unique ⟨ξ, fresh⟩).symm)

#print axioms pack_norm
#print axioms pack_free
#print axioms pack_retained
#print axioms pack_fresh
#print axioms covered
#print axioms only_extra

end Hilbert16.CleanRoom.Route.ScheduledRatioGraph
