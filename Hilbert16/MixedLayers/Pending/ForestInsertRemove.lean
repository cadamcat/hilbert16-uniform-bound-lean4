import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.ForestRemoveValid
/-!
# Reinserting the removed latest event
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem lift_lowerSlot_eq {r : ℕ} (o : Option (Fin (r + 1)))
    (ho : o ≠ some (Fin.last r)) : liftSlot (lowerSlot o) = o := by
  cases o with
  | none => rfl
  | some j =>
    by_cases hj : (j : ℕ) < r
    · simp only [lowerSlot, dif_pos hj, liftSlot, Option.map_some]
      apply congrArg some
      apply Fin.ext
      rfl
    · have hjlast : j = Fin.last r := by
        apply Fin.ext
        have hjlt : (j : ℕ) < r + 1 := j.isLt
        simp only [Fin.val_last]
        omega
      exact (ho (by simp [hjlast])).elim

private theorem map_lift_lowerSlot_eq {r : ℕ} (l : List (Option (Fin (r + 1))))
    (h : ∀ o ∈ l, o ≠ some (Fin.last r)) :
    (l.map lowerSlot).map liftSlot = l := by
  rw [List.map_map]
  calc
    List.map (liftSlot ∘ lowerSlot) l = List.map id l := by
      apply List.map_congr_left
      intro o ho
      simpa using lift_lowerSlot_eq o (h o ho)
    _ = l := List.map_id l

/- Proof sketch. `MixedForest.ext`. Put `p = latestSlot G`, `c = G.children (last r)`,
`a = c.length`; as in `remove_valid`, `G.roots = take p G.roots ++ some (last r) ::
drop (p + 1) G.roots` and no entry of `take p`, `drop (p + 1)` or of any children list of an
earlier event is `some (last r)`. Key fact: `liftSlot (lowerSlot o) = o` whenever
`o ≠ some (last r)` (unfold; `Fin.castSucc_castPred`-type reasoning, `Fin.ext`), so
`(L.map lowerSlot).map liftSlot = L` for such lists (`List.map_map`, `List.map_congr_left`,
`List.map_id`). Index: `Fin.lastCases` on `i`; `insertIndex`, `removeIndex`, `latestLabel`.
Children: for `i.castSucc` use the key fact; for `last r`, `((removeRoots G).drop p).take a`
is `(c.map lowerSlot)` (`List.map_append`, `List.drop_append_of_le_length` with
`(take p _).length = p`, `List.take_append_of_le_length`), then the key fact. Roots:
`(removeRoots G).take p` and `(removeRoots G).drop (p + a)` are the lowered `take p G.roots` and
`drop (p + 1) G.roots`; lift them back and reassemble. -/
/-- Reinserting the removed latest event gives back the forest. -/
theorem MixedForest.insert_remove {S : MixedSpec} {r k : ℕ} (G : MixedForest S (r + 1) (k + 1)) :
    MixedForest.insert G.remove.1 G.remove.2.1 G.remove.2.2 = G := by
  let p := latestSlot G
  let x : Option (Fin (r + 1)) := some (Fin.last r)
  let c := G.children (Fin.last r)
  have hchildLast : ∀ parent, (G.children parent).count x = 0 := by
    intro parent
    apply List.count_eq_zero.mpr
    intro hm
    exact (not_lt_of_ge (Fin.le_last parent)) (G.chronological parent _ hm)
  have hrootCount : G.roots.count x = 1 := by
    have ho := G.occurrence (Fin.last r)
    simp [x, hchildLast] at ho
    exact ho
  have hxmem : x ∈ G.roots := (List.count_pos_iff).mp (by rw [hrootCount]; decide)
  have hp : p < G.roots.length := by
    dsimp [p, latestSlot]
    exact List.idxOf_lt_length_of_mem hxmem
  have hget : G.roots[p] = x := by
    simpa [p, latestSlot, x] using
      (List.idxOf_get (l := G.roots) (a := x) hp)
  have hdrop : G.roots.drop p = x :: G.roots.drop (p + 1) := by
    rw [List.drop_eq_getElem_cons hp, hget]
  have hsplit : G.roots = G.roots.take p ++ x :: G.roots.drop (p + 1) := by
    calc
      G.roots = G.roots.take p ++ G.roots.drop p := (List.take_append_drop p G.roots).symm
      _ = G.roots.take p ++ x :: G.roots.drop (p + 1) := by rw [hdrop]
  have hnotPrefix : x ∉ G.roots.take p := by
    intro hm
    have hi := (List.mem_take_iff_idxOf_lt hxmem).mp hm
    dsimp [p, latestSlot] at hi
    exact (Nat.lt_irrefl _ hi)
  have hnotSuffix : x ∉ G.roots.drop (p + 1) := by
    have hcount := hrootCount
    rw [hsplit, List.count_append, List.count_cons] at hcount
    have hpre : (G.roots.take p).count x = 0 := List.count_eq_zero.mpr hnotPrefix
    simp [hpre] at hcount
    have hzero : (G.roots.drop (p + 1)).count x = 0 := by omega
    exact (List.count_eq_zero.mp hzero)
  have hnotChildren : ∀ o ∈ c, o ≠ x := by
    intro o ho hEq
    have hEq' : o = some (Fin.last r) := by simpa [x] using hEq
    have hmem : some (Fin.last r) ∈ c := hEq' ▸ ho
    exact (not_lt_of_ge (Fin.le_last (Fin.last r))) (G.chronological _ _ hmem)
  have hnotPrefixMap : ∀ o ∈ G.roots.take p, o ≠ x := by
    intro o ho hEq
    exact hnotPrefix (hEq ▸ ho)
  have hnotSuffixMap : ∀ o ∈ G.roots.drop (p + 1), o ≠ x := by
    intro o ho hEq
    exact hnotSuffix (hEq ▸ ho)
  let A := (G.roots.take p).map lowerSlot
  let B := c.map lowerSlot
  let D := (G.roots.drop (p + 1)).map lowerSlot
  have hA_length : A.length = p := by
    simp only [A, List.length_map, List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt hp)
  have hB_length : B.length = c.length := by simp [B]
  have hAB_length : (A ++ B).length = p + c.length := by
    simp only [List.length_append, hA_length, hB_length]
  have hAB_bound : p + c.length ≤ (A ++ B).length := by
    rw [hAB_length]
  have hremoveRoots : G.remove.2.2.roots = A ++ (B ++ D) := by
    simp [MixedForest.remove, removeRoots, A, B, D, p, c,
      List.map_append]
  have htakeRoots : (G.remove.2.2.roots).take p = (G.roots.take p).map lowerSlot := by
    rw [hremoveRoots, List.take_append_of_le_length (by rw [hA_length])]
    change A.take p = A
    simp [hA_length]
  have hdropRoots : (G.remove.2.2.roots).drop (p + c.length) =
      (G.roots.drop (p + 1)).map lowerSlot := by
    have hdropAB : (A ++ B).drop (p + c.length) = [] := by
      rw [← hAB_length]
      simp
    rw [hremoveRoots, ← List.append_assoc, List.drop_append_of_le_length hAB_bound]
    rw [hdropAB]
    simp [D]
  have hchildRoots : ((G.remove.2.2.roots).drop p).take c.length = c.map lowerSlot := by
    rw [hremoveRoots, List.drop_append_of_le_length (by rw [hA_length])]
    rw [← hA_length, List.drop_length, List.nil_append]
    rw [List.take_append_of_le_length (by rw [hB_length])]
    change B.take c.length = B
    rw [← hB_length]
    simp
  have htakeRoots' : (removeRoots G).take p = A := by
    simpa [MixedForest.remove, A, List.map_take] using htakeRoots
  have hdropRoots' : (removeRoots G).drop (p + c.length) = D := by
    simpa [MixedForest.remove, D, List.map_drop] using hdropRoots
  apply MixedForest.ext
  · funext i
    induction i using Fin.lastCases with
    | last =>
        simp [MixedForest.insert, insertIndex, MixedForest.remove, latestLabel]
    | cast i =>
        simp [MixedForest.insert, insertIndex, MixedForest.remove, removeIndex]
  · funext i
    induction i using Fin.lastCases with
    | last =>
        simp only [MixedForest.insert, insertChildren, MixedForest.remove, latestLabel,
          Fin.lastCases_last]
        have hchildRoots' :
            ((removeRoots G).drop (latestSlot G)).take (G.children (Fin.last r)).length =
              c.map lowerSlot := by
          simpa [p, c, MixedForest.remove] using hchildRoots
        rw [hchildRoots']
        exact map_lift_lowerSlot_eq c hnotChildren
    | cast i =>
        simp only [MixedForest.insert, insertChildren, MixedForest.remove, removeChildren,
          Fin.lastCases_castSucc]
        exact map_lift_lowerSlot_eq (G.children i.castSucc) (by
          intro o ho hEq
          have hmem : some (Fin.last r) ∈ G.children i.castSucc := by
            simpa using hEq ▸ ho
          exact (not_lt_of_ge (Fin.le_last i.castSucc))
            (G.chronological _ _ hmem))
  · simp only [MixedForest.insert, insertRoots, MixedForest.remove, latestLabel]
    rw [htakeRoots', hdropRoots']
    change ((G.roots.take p).map lowerSlot).map liftSlot ++
      x :: ((G.roots.drop (p + 1)).map lowerSlot).map liftSlot = G.roots
    rw [map_lift_lowerSlot_eq (G.roots.take p) hnotPrefixMap]
    rw [map_lift_lowerSlot_eq (G.roots.drop (p + 1)) hnotSuffixMap]
    exact hsplit.symm

end Hilbert16.MixedLayers
