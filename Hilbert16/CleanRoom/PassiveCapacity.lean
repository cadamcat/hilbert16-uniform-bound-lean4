import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PassiveSizes
import Hilbert16.CleanRoom.ResidualPath
import Hilbert16.Retest.PrefixSupport
/-! # The number of independent added positions before each promotion

Every exogenous input survives the preceding changes. Before a promotion
the designated residual supplies one further position. It cannot survive
that promotion, even when the remaining changes preserve its numerical
value at a particular input.
Source: `05-elimination.tex:84–98,100–118,254–269,413–418,660–668`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k a b d x y t : ℕ}

namespace Shape

open Classical in
def passiveInputs (old : Fin b → Fin (n + k)) (ss : List (Shape m k)) : Finset (Fin (n + k)) :=
  Finset.univ.filter fun i => i ∉ range old ∧ ∃ q, Follows Shape.keeps ss (InputPlace.ofIndex i) q

theorem mem_passiveInputs {old : Fin b → Fin (n + k)} {ss : List (Shape m k)}
    {i : Fin (n + k)} : i ∈ passiveInputs old ss ↔
      i ∉ range old ∧ ∃ q, Follows Shape.keeps ss (InputPlace.ofIndex i) q := by
  simp [passiveInputs]

theorem passiveInputs_append (old : Fin b → Fin (n + k)) (ss rest : List (Shape m k)) :
    passiveInputs old (ss ++ rest) ⊆ passiveInputs old ss := by
  intro i hi
  obtain ⟨added, q, follows⟩ := mem_passiveInputs.mp hi
  obtain ⟨z, first, _⟩ := (follows_append _ _ _ _ _).mp follows
  exact mem_passiveInputs.mpr ⟨added, z, first⟩

theorem fits_unique {ss : List (Shape m k)}
    (left : Follows Shape.fits ss a x) (right : Follows Shape.fits ss a y) : x = y := by
  induction ss generalizing a with
  | nil => exact (show a = x from left).symm.trans right
  | cons s ss ih =>
    obtain ⟨u, h, tail⟩ := left
    obtain ⟨v, g, rest⟩ := right
    obtain rfl : u = v := by cases s <;> exact h.2.trans g.2.symm
    exact ih tail rest

end Shape

namespace Change

open Shape

theorem passiveInputs_before_promotion {old : Fin b → Fin (n + k)}
    {cs : List (Change m k)} {p : Promotion a m k} {r : Space a}
    {v : Option (PacketFormula d (a + 1) m k)}
    (hc : cs[t]? = some (.promotion d r p v))
    (origin : ∃ i ∉ range old, Change.preserves (cs.take t) (InputPlace.ofIndex i)
        (InputPlace.residual p.residual)) :
    (passiveInputs old ((cs.take (t + 1)).filterMap Change.shape)).card <
      (passiveInputs old ((cs.take t).filterMap Change.shape)).card := by
  apply Finset.card_lt_card
  have sub : passiveInputs old ((cs.take (t + 1)).filterMap Change.shape) ⊆
      passiveInputs old ((cs.take t).filterMap Change.shape) := by
    rw [List.take_add_one, List.filterMap_append]
    exact passiveInputs_append _ _ _
  refine ⟨sub, fun other => ?_⟩
  obtain ⟨i, added, path⟩ := origin
  have now := other ((mem_passiveInputs (i := i)).mpr ⟨added, _, path⟩)
  obtain ⟨_, q, survives⟩ := mem_passiveInputs.mp now
  have step : (cs.take (t + 1))[t]? = some (.promotion d r p v) := by
    rw [List.getElem?_take_of_lt (Nat.lt_succ_self _), hc]
  have prior : Change.preserves ((cs.take (t + 1)).take t) (InputPlace.ofIndex i)
      (InputPlace.residual p.residual) := by
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
    exact path
  exact Change.preserves.ne_residual survives step prior rfl

theorem passiveInputs_step {old : Fin b → Fin (n + k)} {cs : List (Change m k)}
    {c : Change m k} (hc : cs[t]? = some c)
    (before : Follows Shape.fits ((cs.take t).filterMap Change.shape) n x)
    (after : Follows Shape.fits ((cs.take (t + 1)).filterMap Change.shape) n y)
    (whole : ∀ l, c ≠ .restrict l)
    (residual : ∀ {l d : ℕ} {r : Space l} {p : Promotion l m k}
      {v : Option (PacketFormula d (l + 1) m k)}, c = .promotion d r p v →
      ∃ i ∉ range old, Change.preserves (cs.take t) (InputPlace.ofIndex i)
        (InputPlace.residual p.residual))
    (enough : b ≤ y + k ∧ y + k ≤ b +
      (passiveInputs old ((cs.take (t + 1)).filterMap Change.shape)).card) :
    b ≤ x + k ∧ x + k ≤ b + (passiveInputs old ((cs.take t).filterMap Change.shape)).card := by
  rw [List.take_add_one, hc, Option.toList_some, List.filterMap_append, follows_append] at after
  obtain ⟨u, part, last⟩ := after
  obtain rfl := Shape.fits_unique before part
  have sub : passiveInputs old ((cs.take (t + 1)).filterMap Change.shape) ⊆
      passiveInputs old ((cs.take t).filterMap Change.shape) := by
    rw [List.take_add_one, List.filterMap_append]
    exact passiveInputs_append _ _ _
  have unchanged (eq : x = y) : b ≤ x + k ∧ x + k ≤ b +
      (passiveInputs old ((cs.take t).filterMap Change.shape)).card := by
    rw [eq]
    exact ⟨enough.1, enough.2.trans (Nat.add_le_add_left (Finset.card_le_card sub) _)⟩
  cases c with
  | restrict l => exact (whole l rfl).elim
  | promotion =>
    have more := passiveInputs_before_promotion hc (residual rfl)
    obtain ⟨z, pair, rfl⟩ := last
    have eq := pair.1
    have eq' := pair.2
    omega
  | store | narrow | select | adjust => exact unchanged last
  | _ =>
    obtain ⟨_, h, rfl⟩ := last
    exact unchanged (h.1.trans h.2.symm)

theorem passiveInputs_prefix {old : Fin b → Fin (n + k)} {cs : List (Change m k)}
    (width : ℕ → ℕ)
    (sizes : ∀ i, Follows Shape.fits ((cs.take i).filterMap Change.shape) n (width i))
    (whole : ∀ l, Change.restrict l ∉ cs)
    (residual : ∀ {i l d : ℕ} {r : Space l} {p : Promotion l m k}
      {v : Option (PacketFormula d (l + 1) m k)}, cs[i]? = some (.promotion d r p v) →
      ∃ j ∉ range old, Change.preserves (cs.take i) (InputPlace.ofIndex j)
        (InputPlace.residual p.residual))
    (last : b ≤ width cs.length + k ∧ width cs.length + k ≤ b +
      (passiveInputs old (cs.filterMap Change.shape)).card) (ht : t ≤ cs.length) :
    b ≤ width t + k ∧ width t + k ≤ b +
      (passiveInputs old ((cs.take t).filterMap Change.shape)).card := by
  refine Nat.decreasingInduction (motive := fun i _ => b ≤ width i + k ∧ width i + k ≤ b +
    (passiveInputs old ((cs.take i).filterMap Change.shape)).card) ?_ ?_ ht
  · intro i hi next
    have hc : cs[i]? = some cs[i] := List.getElem?_eq_getElem hi
    refine passiveInputs_step hc (sizes i) (sizes (i + 1)) ?_ ?_ next
    · intro l eq
      exact whole l (eq ▸ List.getElem_mem hi)
    · intro l d r p v h
      exact residual (hc.trans (congrArg some h))
  · rwa [List.take_length]

#print axioms passiveInputs_prefix
#print axioms passiveInputs_before_promotion
#print axioms passiveInputs_step
end Change
end Hilbert16.CleanRoom
