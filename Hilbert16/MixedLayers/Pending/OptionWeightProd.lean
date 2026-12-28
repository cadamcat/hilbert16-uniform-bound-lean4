import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.Count
import Mathlib.Data.Fintype.Basic
/-!
# Products of two-valued weights along a word of optional labels
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. Induction on `L` with `List.count_cons`, `pow_succ` and
`mul_comm`/`mul_left_comm`; `L.length - L.count none` grows by one exactly on a
`some` entry (`List.count_le_length` keeps the subtraction honest). -/
/-- A word weighted by `wn` on `none` entries and `ws` on `some` entries. -/
theorem list_prod_map_option_elim {r : ℕ} {M : Type*} [CommMonoid M] (L : List (Option (Fin r)))
    (wn ws : M) :
    (L.map (fun o => Option.elim o wn (fun _ => ws))).prod =
      wn ^ L.count none * ws ^ (L.length - L.count none) := by
  induction L with
  | nil => simp
  | cons o xs ih =>
      cases o with
      | none =>
          simp [ih, pow_succ, Nat.add_sub_add_right, mul_assoc, mul_comm]
      | some a =>
          have hcount : xs.count none ≤ xs.length := List.count_le_length
          have hexp : xs.length + 1 - xs.count none =
              (xs.length - xs.count none) + 1 := by omega
          simp [ih, hexp, pow_succ, mul_comm, mul_left_comm]


end Hilbert16.MixedLayers
