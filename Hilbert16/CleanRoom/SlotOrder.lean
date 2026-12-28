import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.ReverseTaylor
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AssignedSlots
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Comparison
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SectionEmbedding
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StoredJetValues
import Hilbert16.CleanRoom.StoredReverse
/-! # Extending the increasing assignment of slot numbers

The initial indices are those of the reverse Taylor stores.
For a new pair of stores, assign their last slots to one
another. This leaves room for intervening helper expressions.
Source: `05-elimination.tex:254–281,307–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r order accuracy pw B depth budget cnt : ℕ}
  {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E U : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {R : LiftRequest X I L}
  {h : I.Earlier E} {dim : I.k = E.k} {slot : ℕ → ℕ} {ν : Fin cnt → Space J.m}

theorem extend_slots {l d : ℕ} (mono : StrictMono slot) (bound : slot l ≤ d) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ (∀ i ≤ l, τ i = slot i) ∧ τ (l + 1) = d + 1 := by
  let τ (i : ℕ) := if i ≤ l then slot i else d + (i - l)
  refine ⟨τ, ?_, fun _ hi => ite_eq_left hi, by simp [τ]⟩
  intro i j less
  change τ i < τ j
  unfold τ
  by_cases hi : i ≤ l
  · rw [ite_eq_left hi]
    split
    · exact mono less
    · have := (mono.monotone hi).trans bound
      omega
  · rw [ite_eq_right hi, ite_eq_right (by omega : ¬ j ≤ l)]
    omega

theorem assignedSlots.start (p : CommonInputs J E R.mode.fresh) :
    R.assignedSlots h dim p (fun i => I.d + 1 + i) pw B budget :=
  ⟨fun _ _ => rfl, fun i later => False.elim (Nat.not_lt_of_ge (Nat.le_of_lt_succ i.isLt) later)⟩

theorem assignedSlots.bound {p : CommonInputs U E R.mode.fresh}
    (prior : R.assignedSlots h dim p slot pw B budget)
    (stored : R.storedReverse h depth ν) : slot U.d ≤ E.d := by
  rcases le_or_gt U.d J.d with first | more
  · let i : Fin (I.d + 1) := ⟨U.d, Nat.lt_succ_of_le (first.trans R.augmented.2.2.1.ge)⟩
    obtain ⟨j, same, _⟩ := stored.base_value i
    rw [prior.1 U.d first]
    exact same.ge.trans (Nat.le_of_lt_succ j.isLt)
  · obtain ⟨j, same, _⟩ := prior.2 (Fin.last U.d) more
    exact same.le.trans (Nat.le_of_lt_succ j.isLt)

#print axioms extend_slots
#print axioms assignedSlots.start
#print axioms assignedSlots.bound

end Hilbert16.CleanRoom.LiftRequest
