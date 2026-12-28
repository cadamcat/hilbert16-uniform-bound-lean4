import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.ForestInsertValid
/-!
# Removing an inserted latest event
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Write `G = MixedForest.insert slot e F`, `a = e.2`, `l = F.roots`
(`l.length = k + a`, `slot ≤ k`). `liftSlot` images are never `some (last r)`
(`Fin.castSucc_ne_last`), so in `G.roots = (take slot l).map liftSlot ++ some (last r) :: …`
the index of `some (last r)` is `slot` (`List.idxOf_append_of_not_mem`, length of the first
part is `slot`): this gives the first component (`Fin.ext`). `G.index (last r) = e.1.1` and
`(G.children (last r)).length = ((drop slot l).take a).length = a` (as `slot + a ≤ k + a`),
so `latestLabel G = e` (`Prod.ext`, `Subtype.ext`). For the forest component use
`Sigma.ext` twice; the last step is a `HEq` between forests whose slot counts `k + a'` and
`k + a` are propositionally equal: prove a helper `HEq` lemma by `subst` and
`MixedForest.ext`. Data: `lowerSlot (liftSlot o) = o` (unfold; `Fin.castSucc` values are `< r`),
so `removeIndex`, `removeChildren` recover `F.index`, `F.children` (`List.map_map`,
`List.map_id`), and `removeRoots G` is `take slot l ++ (drop slot l).take a ++ drop (slot + a) l = l`
(`List.take_append_drop`, `List.drop_drop`). -/
private theorem lower_liftSlot {r : ℕ} (o : Option (Fin r)) :
    lowerSlot (liftSlot o) = o := by
  cases o with
  | none => rfl
  | some i => simp [lowerSlot, liftSlot]

private theorem take_drop_take_append_drop {α : Type} (l : List α) (p a : ℕ) :
    l.take p ++ (l.drop p).take a ++ l.drop (p + a) = l := by
  calc
    l.take p ++ (l.drop p).take a ++ l.drop (p + a) =
        l.take p ++ ((l.drop p).take a ++ (l.drop p).drop a) := by
          rw [List.drop_drop]
          simp only [List.append_assoc]
    _ = l.take p ++ l.drop p := by
      exact congrArg (List.append (l.take p)) (List.take_append_drop a (l.drop p))
    _ = l := List.take_append_drop p l

private theorem mixedForest_heq_of_label_eq {S : MixedSpec} {r k : ℕ}
    (G : MixedForest S (r + 1) (k + 1)) (e : MixedEventLabel S)
    (F : MixedForest S r (k + e.2)) (he : latestLabel G = e)
    (hi : removeIndex G = F.index) (hc : removeChildren G = F.children)
    (hr : removeRoots G = F.roots) : HEq G.remove.2.2 F := by
  cases he
  apply heq_of_eq
  apply MixedForest.ext
  · exact hi
  · exact hc
  · exact hr

/-- Removing an inserted latest event gives back its slot, label and forest. -/
theorem MixedForest.remove_insert {S : MixedSpec} {r k : ℕ} (slot : Fin (k + 1))
    (e : MixedEventLabel S) (F : MixedForest S r (k + e.2)) :
    (MixedForest.insert slot e F).remove = ⟨slot, e, F⟩ := by
  let G := MixedForest.insert slot e F
  have hslot_le_k : (slot : ℕ) ≤ k := Nat.le_of_lt_succ slot.isLt
  have hprefix_not : some (Fin.last r) ∉ (F.roots.take (slot : ℕ)).map liftSlot := by
    intro hmem
    rcases List.mem_map.mp hmem with ⟨o, ho, hEq⟩
    cases o with
    | none => simp [liftSlot] at hEq
    | some i => simp [liftSlot, Fin.castSucc_ne_last] at hEq
  have hprefix_len : (F.roots.take (slot : ℕ)).length = slot := by
    rw [List.length_take, F.roots_length]
    exact Nat.min_eq_left (by omega)
  have hslot : latestSlot G = slot.val := by
    dsimp [latestSlot, G, MixedForest.insert]
    rw [insertRoots, List.idxOf_append]
    rw [if_neg hprefix_not]
    simp only [List.idxOf_cons, beq_self_eq_true, ite_true, Nat.zero_add,
      List.length_map, hprefix_len]
  have harityBound : e.2 ≤ (F.roots.drop (slot : ℕ)).length := by
    rw [List.length_drop, F.roots_length]
    omega
  have hlabel : latestLabel G = e := by
    apply Prod.ext
    · apply Subtype.ext
      simp [G, latestLabel, MixedForest.insert, insertIndex]
    · dsimp [G, latestLabel, MixedForest.insert, insertChildren]
      simp only [Fin.lastCases_last, List.length_map, List.length_take,
        List.length_drop, F.roots_length]
      omega
  have hindex : removeIndex G = F.index := by
    funext i
    simp [removeIndex, G, MixedForest.insert, insertIndex, Fin.lastCases_castSucc]
  have hchildren : removeChildren G = F.children := by
    funext i
    simp only [removeChildren, G, MixedForest.insert, insertChildren,
      Fin.lastCases_castSucc, List.map_map]
    simp [Function.comp_def, lower_liftSlot]
  have hroots : removeRoots G = F.roots := by
    let u := (F.roots.take (slot : ℕ)).map liftSlot
    let v := (F.roots.drop ((slot : ℕ) + e.2)).map liftSlot
    have huLen : u.length = (slot : ℕ) := by
      dsimp [u]
      rw [List.length_map]
      exact hprefix_len
    have htakeList : (u ++ some (Fin.last r) :: v).take (slot : ℕ) = u := by
      calc
        (u ++ some (Fin.last r) :: v).take (slot : ℕ) = u.take (slot : ℕ) :=
          List.take_append_of_le_length (by omega)
        _ = u := by rw [← huLen]; exact List.take_length
    have hdropList : (u ++ some (Fin.last r) :: v).drop ((slot : ℕ) + 1) = v := by
      calc
        (u ++ some (Fin.last r) :: v).drop ((slot : ℕ) + 1) =
            (u ++ some (Fin.last r) :: v).drop (u.length + 1) := by rw [huLen]
        _ = v := by
          rw [← List.drop_drop (i := 1) (j := u.length), List.drop_left]
          simp
    have htake : G.roots.take (slot : ℕ) =
        u := by
      change (u ++ some (Fin.last r) :: v).take (slot : ℕ) = u
      exact htakeList
    have hdrop : G.roots.drop ((slot : ℕ) + 1) =
        v := by
      change (u ++ some (Fin.last r) :: v).drop ((slot : ℕ) + 1) = v
      exact hdropList
    have hchild : G.children (Fin.last r) =
        ((F.roots.drop (slot : ℕ)).take e.2).map liftSlot := by
      simp [G, MixedForest.insert, insertChildren, Fin.lastCases_last]
    change ((G.roots.take (latestSlot G) ++ G.children (Fin.last r) ++
      G.roots.drop (latestSlot G + 1)).map lowerSlot) = F.roots
    rw [hslot, htake, hchild, hdrop]
    simpa [u, v, List.map_append, List.map_map, Function.comp_def,
      lower_liftSlot] using take_drop_take_append_drop F.roots (slot : ℕ) e.2
  apply Sigma.ext
  · exact Fin.ext hslot
  · apply heq_of_eq
    apply Sigma.ext hlabel
    exact mixedForest_heq_of_label_eq G e F hlabel hindex hchildren hroots

end Hilbert16.MixedLayers
