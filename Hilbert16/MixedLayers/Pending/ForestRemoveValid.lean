import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Forests
/-!
# Removing the latest event keeps an ordered forest
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem lowerSlot_eq_some_iff {r : ℕ} (x : Option (Fin (r + 1))) (j : Fin r) :
    lowerSlot x = some j ↔ x = some j.castSucc := by
  cases x with
  | none => simp [lowerSlot]
  | some c =>
    by_cases hc : (c : ℕ) < r
    · simp only [lowerSlot, dif_pos hc, Option.some.injEq]
      constructor <;> intro h <;> apply Fin.ext <;> simpa using congrArg Fin.val h
    · have hne : c ≠ j.castSucc := by
        intro h
        have hv : (c : ℕ) = (j : ℕ) := by simpa using congrArg Fin.val h
        omega
      simp [lowerSlot, hc, hne]

private theorem lowerSlot_eq_none_iff {r : ℕ} (x : Option (Fin (r + 1))) :
    lowerSlot x = none ↔ x = none ∨ x = some (Fin.last r) := by
  cases x with
  | none => simp [lowerSlot]
  | some c =>
    by_cases hc : (c : ℕ) < r
    · constructor
      · intro h
        simp [lowerSlot, hc] at h
      · rintro (h | h)
        · cases h
        · injection h with h
          have hv : (c : ℕ) = r := by simpa using congrArg Fin.val h
          omega
    · have hval : (c : ℕ) = r := by omega
      have hlast : c = Fin.last r := by
        apply Fin.ext
        simp [hval]
      simpa [lowerSlot, hlast]

private theorem count_map_lowerSlot {r : ℕ} (L : List (Option (Fin (r + 1))))
    (j : Fin r) :
    (L.map lowerSlot).count (some j) = L.count (some j.castSucc) := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.count_cons, ih]
    have hbeq : (lowerSlot x == some j) = (x == some j.castSucc) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      exact (lowerSlot_eq_some_iff x j)
    rw [hbeq]

/- Proof sketch. `some (last r)` is never a child (`G.chronological` would give
`last r < parent`, impossible: `Fin.le_last`), so by `G.occurrence (last r)` its roots count
is `1`; hence it is a member and `p = latestSlot G < (G.roots).length = k + 1`
(`List.idxOf_lt_length_of_mem`), `G.roots[p] = some (last r)` (`List.idxOf_get`/
`List.getElem_idxOf`), and `some (last r)` occurs in neither `take p` nor `drop (p + 1)`
(`G.roots = take p ++ some (last r) :: drop (p + 1)`, `List.count_append`). Length:
`p + a + (k + 1 - (p + 1)) = k + a` with `a = (G.children (last r)).length`. Key count fact:
for any list `L` of slots and `j : Fin r`, `(L.map lowerSlot).count (some j) =
L.count (some j.castSucc)` (induction on `L`; `lowerSlot (some c) = some j ↔ c = j.castSucc`,
`lowerSlot none = none`). Chronological: entries `some c` of `G.children i.castSucc` have
`c < i.castSucc` (`G.chronological`), so `c = c'.castSucc` with `c' < i` and
`lowerSlot (some c) = some c'`; conversely every `some child` in the mapped list comes from
such an entry (`List.mem_map`, unfold `lowerSlot`). Occurrence: by the count fact, the sum over
`i : Fin r` plus the count in `removeRoots` is the sum over `i.castSucc` plus the counts in
`take p`, `G.children (last r)` and `drop (p + 1)`, which is `G.occurrence j.castSucc`
(`Fin.sum_univ_castSucc`; the dropped root entry `some (last r) ≠ some j.castSucc`).
No undamped input: `lowerSlot o = none` iff `o = none` or `o = some (last r)`; the latter does
not occur in any listed part, so `G.no_undamped_input` applies. -/
/-- Removing the latest event of a forest with `k + 1` slots gives a slot index and
valid data for a forest with `k + arity` slots. -/
theorem remove_valid {S : MixedSpec} {r k : ℕ} (G : MixedForest S (r + 1) (k + 1)) :
    latestSlot G < k + 1 ∧ (removeRoots G).length = k + (latestLabel G).2 ∧
    (∀ parent child, some child ∈ removeChildren G parent → child < parent) ∧
    (∀ child, (∑ parent, (removeChildren G parent).count (some child)) +
      (removeRoots G).count (some child) = 1) ∧
    (S.damped = false → (∀ parent, none ∉ removeChildren G parent) ∧ none ∉ removeRoots G) := by
    have hchildLast : ∀ parent : Fin (r + 1),
        (G.children parent).count (some (Fin.last r)) = 0 := by
      intro parent
      apply List.count_eq_zero.mpr
      intro hmem
      exact (not_lt_of_ge (Fin.le_last parent)) (G.chronological parent _ hmem)
    have hsumLast :
        (∑ parent : Fin (r + 1), (G.children parent).count (some (Fin.last r))) = 0 := by
      apply Finset.sum_eq_zero
      intro parent _
      exact hchildLast parent
    have hrootCountLast : G.roots.count (some (Fin.last r)) = 1 := by
      have h := G.occurrence (Fin.last r)
      rw [hsumLast] at h
      omega
    have hrootMem : some (Fin.last r) ∈ G.roots := by
      by_contra hnot
      have hz := List.count_eq_zero.mpr hnot
      omega

    let p : ℕ := latestSlot G
    have hp : p < G.roots.length := by
      simpa [p, latestSlot] using List.idxOf_lt_length_of_mem hrootMem
    have hget : G.roots[p] = some (Fin.last r) := by
      simpa [p, latestSlot] using List.getElem_idxOf hp
    have hdrop : G.roots.drop p = some (Fin.last r) :: G.roots.drop (p + 1) := by
      rw [List.drop_eq_getElem_cons hp, hget]
    have hrootsSplit :
        G.roots = G.roots.take p ++ some (Fin.last r) :: G.roots.drop (p + 1) := by
      calc
        G.roots = G.roots.take p ++ G.roots.drop p := (List.take_append_drop p G.roots).symm
        _ = G.roots.take p ++ some (Fin.last r) :: G.roots.drop (p + 1) := by rw [hdrop]

    have hpartsLast : G.roots.count (some (Fin.last r)) =
        (G.roots.take p).count (some (Fin.last r)) + 1 +
          (G.roots.drop (p + 1)).count (some (Fin.last r)) := by
      conv_lhs => rw [hrootsSplit]
      simp only [List.count_append, List.count_cons_self]
      omega
    have htakeLast : (G.roots.take p).count (some (Fin.last r)) = 0 := by
      omega
    have hdropLast : (G.roots.drop (p + 1)).count (some (Fin.last r)) = 0 := by
      omega
    have htakeNoLast : some (Fin.last r) ∉ G.roots.take p :=
      List.count_eq_zero.mp htakeLast
    have hdropNoLast : some (Fin.last r) ∉ G.roots.drop (p + 1) :=
      List.count_eq_zero.mp hdropLast

    have hpK : p < k + 1 := by simpa [G.roots_length] using hp
    have hslot : latestSlot G < k + 1 := by simpa [p] using hpK
    refine ⟨hslot, ?_, ?_, ?_, ?_⟩
    · change ((G.roots.take p ++ G.children (Fin.last r) ++ G.roots.drop (p + 1)).map
        lowerSlot).length = k + (G.children (Fin.last r)).length
      simp only [List.length_map, List.length_append, List.length_cons]
      rw [List.length_take_of_le (Nat.le_of_lt hp), List.length_drop, G.roots_length]
      omega
    · intro parent child hmem
      change some child ∈ (G.children parent.castSucc).map lowerSlot at hmem
      rcases List.mem_map.mp hmem with ⟨x, hx, hmap⟩
      have hx' := (lowerSlot_eq_some_iff x child).mp hmap
      rw [hx'] at hx
      exact (Fin.castSucc_lt_castSucc_iff).mp (G.chronological parent.castSucc child.castSucc hx)
    · intro j
      have hrootParts : G.roots.count (some j.castSucc) =
          (G.roots.take p).count (some j.castSucc) +
            (G.roots.drop (p + 1)).count (some j.castSucc) := by
        have hne : some (Fin.last r) ≠ some j.castSucc := by
          intro h
          injection h with h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        conv_lhs => rw [hrootsSplit]
        rw [List.count_append, List.count_cons_of_ne hne]
      have hocc := G.occurrence (j.castSucc)
      rw [Fin.sum_univ_castSucc, hrootParts] at hocc
      change (∑ parent : Fin r,
          ((G.children parent.castSucc).map lowerSlot).count (some j)) +
          ((G.roots.take p ++ G.children (Fin.last r) ++ G.roots.drop (p + 1)).map
            lowerSlot).count (some j) = 1
      simp only [List.map_append, List.count_append, count_map_lowerSlot]
      omega
    · intro hd
      have hno := G.no_undamped_input hd
      constructor
      · intro parent hmem
        change none ∈ (G.children parent.castSucc).map lowerSlot at hmem
        rcases List.mem_map.mp hmem with ⟨x, hx, hmap⟩
        rcases (lowerSlot_eq_none_iff x).mp hmap with hnone | hlast
        · rw [hnone] at hx
          exact hno.1 _ hx
        · rw [hlast] at hx
          exact (not_lt_of_ge (Fin.le_last (parent.castSucc)))
            (G.chronological parent.castSucc (Fin.last r) hx)
      · intro hmem
        change none ∈ (G.roots.take p ++ G.children (Fin.last r) ++
          G.roots.drop (p + 1)).map lowerSlot at hmem
        rcases List.mem_map.mp hmem with ⟨x, hx, hmap⟩
        rcases List.mem_append.mp hx with hleft | hright
        · rcases List.mem_append.mp hleft with htake | hchildren
          · rcases (lowerSlot_eq_none_iff x).mp hmap with hnone | hlast
            · rw [hnone] at htake
              exact hno.2 (List.mem_of_mem_take htake)
            · rw [hlast] at htake
              exact htakeNoLast htake
          · rcases (lowerSlot_eq_none_iff x).mp hmap with hnone | hlast
            · rw [hnone] at hchildren
              exact hno.1 _ hchildren
            · rw [hlast] at hchildren
              exact (not_lt_of_ge (Fin.le_last (Fin.last r)))
                (G.chronological (Fin.last r) (Fin.last r) hchildren)
        · rcases (lowerSlot_eq_none_iff x).mp hmap with hnone | hlast
          · rw [hnone] at hright
            exact hno.2 (List.mem_of_mem_drop hright)
          · rw [hlast] at hright
            exact hdropNoLast hright

end Hilbert16.MixedLayers
