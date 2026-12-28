import Mathlib.Data.List.OfFn
import Hilbert16.TerminalModels.MultilinearCoordinates
/-!
# Coordinate words split along the product of two coordinates

For two distinct coordinates `r` and `t` and a shift `s`, a word with
`count t + s ≤ count r` is rewritten as a word in which `count t` factors `x_r x_t`
are replaced by the new variable in slot `t`, and `s` factors `x_r` are removed.
Evaluated at the point where slot `t` holds `x_r x_t`, the new word times `x_r ^ s`
is the old monomial.
-/

noncomputable section

namespace Hilbert16.SetCells.Series

variable {N : ℕ}

/-- The letters other than `r` and `t`. -/
def ordinaryWord (r t : Fin N) (l : List (Fin N)) : List (Fin N) :=
  l.filter (fun j => j != r && j != t)

/-- The split word. -/
def splitWord (r t : Fin N) (s : ℕ) (l : List (Fin N)) : List (Fin N) :=
  ordinaryWord r t l ++ List.replicate (l.count r - l.count t - s) r ++
    List.replicate (l.count t) t

theorem word_length_split {r t : Fin N} (hrt : r ≠ t) (l : List (Fin N)) :
    (ordinaryWord r t l).length + l.count r + l.count t = l.length := by
  induction l with
  | nil => simp [ordinaryWord]
  | cons j l ih =>
    by_cases hr : j = r
    · subst j
      simpa [ordinaryWord, hrt, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        congrArg Nat.succ ih
    · by_cases ht : j = t
      · subst j
        simpa [ordinaryWord, hr, Ne.symm hrt, Nat.add_assoc, Nat.add_comm,
          Nat.add_left_comm] using congrArg Nat.succ ih
      · simpa [ordinaryWord, hr, ht, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          congrArg Nat.succ ih

theorem splitWord_length {r t : Fin N} (s : ℕ) (l : List (Fin N))
    (hc : l.count t + s ≤ l.count r) :
    (splitWord r t s l).length = (ordinaryWord r t l).length + l.count r - s := by
  simp only [splitWord, List.length_append, List.length_replicate]
  omega

/-- Only old degrees at most twice the new degree plus the shift contribute. -/
theorem old_degree_le {r t : Fin N} (hrt : r ≠ t) (s : ℕ) (l : List (Fin N))
    (hc : l.count t + s ≤ l.count r) :
    l.length ≤ 2 * (splitWord r t s l).length + s := by
  have hsplit := word_length_split hrt l
  rw [splitWord_length s l hc]
  omega

/-- The substitution putting `x_r x_t` in slot `t`. -/
def blowupMap {𝕜 : Type*} [CommMonoid 𝕜] (r t : Fin N) (x : Fin N → 𝕜) : Fin N → 𝕜 :=
  fun j => if j = t then x r * x j else x j

theorem word_product_split {𝕜 : Type*} [CommMonoid 𝕜] {r t : Fin N} (hrt : r ≠ t)
    (l : List (Fin N)) (x : Fin N → 𝕜) :
    (l.map x).prod = ((ordinaryWord r t l).map x).prod * x r ^ l.count r *
      x t ^ l.count t := by
  induction l with
  | nil => simp [ordinaryWord]
  | cons j l ih =>
    by_cases hr : j = r
    · subst j
      simpa [ordinaryWord, hrt, pow_succ, mul_comm, mul_left_comm, mul_assoc] using
        congrArg (fun z => x r * z) ih
    · by_cases ht : j = t
      · subst j
        simpa [ordinaryWord, hr, Ne.symm hrt, pow_succ, mul_comm, mul_left_comm,
          mul_assoc] using congrArg (fun z => x t * z) ih
      · simpa [ordinaryWord, hr, ht, mul_comm, mul_left_comm, mul_assoc] using
          congrArg (fun z => x j * z) ih

theorem ordinary_word_map {𝕜 : Type*} [CommMonoid 𝕜] (r t : Fin N)
    (l : List (Fin N)) (x : Fin N → 𝕜) :
    (ordinaryWord r t l).map (blowupMap r t x) = (ordinaryWord r t l).map x := by
  apply List.map_congr_left
  intro j hj
  have ht : j ≠ t := by
    have h : j ≠ r ∧ j ≠ t := by
      simpa only [Bool.and_eq_true, bne_iff_ne] using (List.mem_filter.mp hj).2
    exact h.2
  simp [blowupMap, ht]

/-- On a retained word the split monomial, times `x_r ^ s`, pulls back to the
original monomial. -/
theorem split_word_product {𝕜 : Type*} [CommMonoid 𝕜] {r t : Fin N} (hrt : r ≠ t) (s : ℕ)
    (l : List (Fin N)) (x : Fin N → 𝕜) (hc : l.count t + s ≤ l.count r) :
    ((splitWord r t s l).map (blowupMap r t x)).prod * x r ^ s = (l.map x).prod := by
  rw [splitWord, List.map_append, List.prod_append, List.map_append, List.prod_append,
    ordinary_word_map, List.map_replicate, List.prod_replicate,
    List.map_replicate, List.prod_replicate]
  simp only [blowupMap, ite_true, if_neg hrt, mul_pow]
  rw [word_product_split hrt l x]
  have e : l.count r = (l.count r - l.count t - s) + l.count t + s := by omega
  conv_rhs => rw [e]
  rw [pow_add, pow_add]
  ac_rfl

end Hilbert16.SetCells.Series
