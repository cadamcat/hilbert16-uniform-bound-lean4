import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.OwningSymbols.FiniteRequestUnion
/-! # Held coverage in finite request unions

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- A prepared pair with the same held joins can be read in any larger
realized request at the original end of the pair. -/
theorem heldItemsCovered_refine_left {S O Q : PacketRequest m n k b}
    (prepared : S.Refines O) (joins : O.retainedJoins = S.retainedJoins)
    (held : HeldItemsCovered S Q) : HeldItemsCovered O Q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j joined x listed touches
    exact prepared.1 (held.labels j (joins ▸ joined) x listed touches)
  · intro j joined u used touches
    exact prepared.2.2.2.1 u (held.uses j (joins ▸ joined) u used touches)
  · intro j joined r selected
    exact (held.normalizations j (joins ▸ joined) r selected).imp (fun old => prepared.2.2.2.2.2.2.2.1 old) id
  · intro j joined t selected touches fresh
    exact prepared.1 (held.transitions j (joins ▸ joined) t selected touches
      (fun old => fresh (prepared.2.2.2.2.2.2.1 t old)))
  · intro j joined t selected earlier
    exact prepared.2.2.2.2.2.2.1 t (held.earlierTransitions j (joins ▸ joined) t selected earlier)

/-- Componentwise item coverage descends to the union of two preparations
whose retained joins coincide. Word transport is a separate premise of the
consumer. -/
theorem heldItemsCovered_unionReq {P S Q T : PacketRequest m n k b}
    (joins : P.retainedJoins = S.retainedJoins)
    (left : HeldItemsCovered P Q) (right : HeldItemsCovered S T) :
    HeldItemsCovered (unionReq P S) (unionReq Q T) := by
  classical
  have leftJoins : (unionReq P S).retainedJoins = P.retainedJoins := by
    change P.retainedJoins ∪ S.retainedJoins = P.retainedJoins
    rw [← joins, Finset.union_self]
  have payLeft := heldItemsCovered_refine_left (unionReq_refines_left P S) leftJoins left
  have payRight := heldItemsCovered_refine_left (unionReq_refines_right P S)
    (leftJoins.trans joins) right
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j joined x listed touches
    exact (Finset.mem_union.mp listed).elim
      (fun lhs => payLeft.labels j joined x lhs touches)
      (fun rhs => payRight.labels j joined x rhs touches)
  · intro j joined u used touches
    exact (List.mem_append.mp used).elim
      (fun lhs => payLeft.uses j joined u lhs touches)
      (fun rhs => payRight.uses j joined u rhs touches)
  · intro j joined r selected
    exact (Finset.mem_union.mp selected).elim
      (payLeft.normalizations j joined r) (payRight.normalizations j joined r)
  · intro j joined t selected touches fresh
    exact (List.mem_append.mp selected).elim
      (fun lhs => payLeft.transitions j joined t lhs touches fresh)
      (fun rhs => payRight.transitions j joined t rhs touches fresh)
  · intro j joined t selected earlier
    exact (List.mem_append.mp selected).elim
      (fun lhs => payLeft.earlierTransitions j joined t lhs earlier)
      (fun rhs => payRight.earlierTransitions j joined t rhs earlier)

/-- Fixed zero items can be carried through refinement of the earlier request. -/
theorem withZeros_mono {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) {P S : PacketRequest m n k b}
    (refines : P.Refines S) : (withZeros C P).Refines (withZeros C S) := by
  classical
  obtain ⟨labels, joins, words, uses, side, eps, transitions, norms,
    jet, taylor, backstep, larger, smaller, domains⟩ := refines
  exact ⟨Finset.union_subset_union labels Finset.Subset.rfl, joins, words,
    fun u mem => (List.mem_append.mp mem).elim
      (fun old => List.mem_append_left _ (uses u old)) (List.mem_append_right _),
    side, eps, transitions, norms, jet, taylor, backstep, larger, smaller, domains⟩

/-- One earlier request which pays two later requests pays their union. -/
theorem heldPreparationItems_unionReq_right {O Q T : PacketRequest m n k b}
    (left : HeldPreparationItems O Q) (right : HeldPreparationItems O T) :
    HeldPreparationItems O (unionReq Q T) := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j joined x listed near
    exact (Finset.mem_union.mp listed).elim (fun old => left.1.labels j joined x old near)
      (fun old => right.1.labels j joined x old near)
  · intro j joined u listed near
    exact (List.mem_append.mp listed).elim (fun old => left.1.uses j joined u old near)
      (fun old => right.1.uses j joined u old near)
  · intro j joined r listed
    exact (Finset.mem_union.mp listed).elim (left.1.normalizations j joined r)
      (right.1.normalizations j joined r)
  · intro j joined t listed near fresh
    exact (List.mem_append.mp listed).elim
      (fun old => left.1.transitions j joined t old near fresh)
      (fun old => right.1.transitions j joined t old near fresh)
  · intro j joined t listed near
    exact (List.mem_append.mp listed).elim
      (fun old => left.1.earlierTransitions j joined t old near)
      (fun old => right.1.earlierTransitions j joined t old near)
  · intro j joined
    obtain ⟨ll, lu, lt⟩ := left.2 j joined
    obtain ⟨rl, ru, rt⟩ := right.2 j joined
    refine ⟨?_, ?_, ?_⟩
    · intro x new fresh deeper
      exact (Finset.mem_union.mp new).elim (fun old => ll x old fresh deeper)
        (fun old => rl x old fresh deeper)
    · intro u new fresh owned later
      exact (List.mem_append.mp new).elim (fun old => lu u old fresh owned later)
        (fun old => ru u old fresh owned later)
    · intro t new fresh deeper
      exact (List.mem_append.mp new).elim (fun old => lt t old fresh deeper)
        (fun old => rt t old fresh deeper)

private theorem unionReq_joins {P S : PacketRequest m n k b}
    (joins : P.retainedJoins = S.retainedJoins) :
    (unionReq P S).retainedJoins = P.retainedJoins := by
  classical
  change P.retainedJoins ∪ S.retainedJoins = P.retainedJoins
  rw [← joins, Finset.union_self]

/-- Two paid contributions with the same held joins pay their finite union. -/
theorem heldPreparationItems_unionReq_of_paid {P S Q T : PacketRequest m n k b}
    (joins : P.retainedJoins = S.retainedJoins)
    (left : HeldPreparationItems P Q) (right : HeldPreparationItems S T) :
    HeldPreparationItems (unionReq P S) (unionReq Q T) :=
  heldPreparationItems_unionReq_right
    (left.monoEarlier (unionReq_refines_left P S) (fun _ h => unionReq_joins joins ▸ h))
    (right.monoEarlier (unionReq_refines_right P S) (fun _ h => (unionReq_joins joins).trans joins ▸ h))

/-- Each contribution to the finite union reads the original paid items
and the fixed zero items of the common core. -/
theorem heldPreparationItems_unionReq {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) {P S Q T : PacketRequest m n k b}
    (joins : P.retainedJoins = S.retainedJoins)
    (left : HeldPreparationItems (withZeros C P) Q)
    (right : HeldPreparationItems (withZeros C S) T) :
    HeldPreparationItems (withZeros C (unionReq P S)) (unionReq Q T) :=
  heldPreparationItems_unionReq_right
    (left.monoEarlier (withZeros_mono C (unionReq_refines_left P S))
      (fun _ h => unionReq_joins joins ▸ h))
    (right.monoEarlier (withZeros_mono C (unionReq_refines_right P S))
      (fun _ h => (unionReq_joins joins).trans joins ▸ h))

/-- The union of two preparations with the held joins of the request keeps the
held items. Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313. -/
theorem _root_.Hilbert16.Blueprint.PreparationKeepsHeld.unionReq {Tag : Type} {F : FlagSignature m k}
    {C : PacketCore Tag F n b} {M N : PacketRequest m n k b → PacketRequest m n k b}
    (left : PreparationKeepsHeld C M) (right : PreparationKeepsHeld C N)
    (leftJoins : ∀ R : PacketRequest m n k b, (M R).retainedJoins = R.retainedJoins)
    (rightJoins : ∀ R : PacketRequest m n k b, (N R).retainedJoins = R.retainedJoins) :
    PreparationKeepsHeld C (fun R => unionReq (M R) (N R)) :=
  fun {L _} zeros kept => heldPreparationItems_unionReq_of_paid
    ((leftJoins L).trans (rightJoins L).symm) (left zeros kept) (right zeros kept)

end Hilbert16.OwningSymbols
