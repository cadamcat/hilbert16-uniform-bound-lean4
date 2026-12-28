import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Forests
/-!
# Inserting a latest event keeps an ordered forest
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem count_liftSlot_castSucc {r : ℕ} (l : List (Option (Fin r)))
    (j : Fin r) :
    (l.map liftSlot).count (some j.castSucc) = l.count (some j) := by
  let f : Option (Fin r) → Option (Fin (r + 1)) := Option.map Fin.castSucc
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | none =>
        cases y with
        | none => rfl
        | some y => simp [f] at h
    | some x =>
        cases y with
        | none => simp [f] at h
        | some y =>
            have hxy : x.castSucc = y.castSucc := by simpa [f] using h
            exact congrArg some (Fin.castSucc_injective r hxy)
  simpa [liftSlot, f] using (List.count_map_of_injective l f hf (some j))

private theorem count_liftSlot_last {r : ℕ} (l : List (Option (Fin r))) :
    (l.map liftSlot).count (some (Fin.last r)) = 0 := by
  apply List.count_eq_zero.mpr
  intro hmem
  obtain ⟨old, _, hEq⟩ := List.mem_map.mp hmem
  cases old <;> simp [liftSlot] at hEq

/- Proof sketch. Length: `(take slot l).length = slot` and `(drop (slot + a) l).length =
k + a - (slot + a)` with `l.length = k + a` (`F.roots_length`) and `slot ≤ k`; total `k + 1`.
Chronological: split `parent` with `Fin.lastCases` (`insertChildren`, `Fin.lastCases_last`,
`Fin.lastCases_castSucc`). For `parent = i.castSucc` the children are `liftSlot` images
(`List.mem_map`, `Option.map`), so `child = c.castSucc` with `c < i` (`F.chronological`), and
`Fin.castSucc_lt_castSucc_iff`. For `parent = last r` every child is `some c.castSucc` and
`Fin.castSucc_lt_last`. Occurrence: split `child` with `Fin.lastCases`. For `child = last r`,
no `liftSlot` image equals `some (last r)` (`Fin.castSucc_ne_last`), so every children count
is `0` and the roots count is `1` (`List.count_append`, `List.count_cons`). For
`child = j.castSucc`, `liftSlot` is injective so counts of `some j.castSucc` in mapped lists
equal counts of `some j` (`List.count_map_of_injective`); the roots count is the count in
`take slot l ++ (drop slot l).take a ++ drop (slot + a) l = l` (`List.take_append_drop`,
`List.drop_drop`) minus the middle part, which reappears as the children of the new event;
`Fin.sum_univ_castSucc` and `F.occurrence j` give `1`. No undamped input: `liftSlot o = none`
iff `o = none`, so use `F.no_undamped_input` on `List.mem_take`/`List.mem_drop` members. -/
/-- Inserting a new latest event in root slot `slot` with `a` children of a forest
with `k + a` slots gives valid data for a forest with `k + 1` slots. -/
theorem insert_valid {S : MixedSpec} {r k : ℕ} (slot : Fin (k + 1)) (a : ℕ)
    (F : MixedForest S r (k + a)) :
    (insertRoots F slot a).length = k + 1 ∧
    (∀ parent child, some child ∈ insertChildren F slot a parent → child < parent) ∧
    (∀ child, (∑ parent, (insertChildren F slot a parent).count (some child)) +
      (insertRoots F slot a).count (some child) = 1) ∧
    (S.damped = false → (∀ parent, none ∉ insertChildren F slot a parent) ∧
      none ∉ insertRoots F slot a) := by
  have hslot : (slot : ℕ) ≤ k := by omega
  have hprefix : (slot : ℕ) ≤ F.roots.length := by
    rw [F.roots_length]
    omega
  have hsuffix : (slot : ℕ) + a ≤ F.roots.length := by
    rw [F.roots_length]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [insertRoots, List.length_append, List.length_map,
      List.length_take, List.length_cons, List.length_drop]
    rw [min_eq_left hprefix]
    rw [F.roots_length]
    omega
  · intro parent child hmem
    induction parent using Fin.lastCases with
    | cast i =>
        simp only [insertChildren, Fin.lastCases_castSucc, List.mem_map] at hmem
        obtain ⟨old, hold, hEq⟩ := hmem
        cases old with
        | none => simp [liftSlot] at hEq
        | some c =>
            simp [liftSlot] at hEq
            subst child
            exact Fin.castSucc_lt_castSucc_iff.mpr (F.chronological i c hold)
    | last =>
        simp only [insertChildren, Fin.lastCases_last, List.mem_map] at hmem
        obtain ⟨old, hold, hEq⟩ := hmem
        cases old with
        | none => simp [liftSlot] at hEq
        | some c =>
            simp [liftSlot] at hEq
            subst child
            exact Fin.castSucc_lt_last c
  · intro child
    induction child using Fin.lastCases with
    | last =>
        have hchildren : ∀ parent : Fin (r + 1),
            (insertChildren F slot a parent).count (some (Fin.last r)) = 0 := by
          intro parent
          induction parent using Fin.lastCases with
          | cast i =>
              simp only [insertChildren, Fin.lastCases_castSucc]
              exact count_liftSlot_last _
          | last =>
              simp only [insertChildren, Fin.lastCases_last]
              exact count_liftSlot_last _
        have hroots : (insertRoots F slot a).count (some (Fin.last r)) = 1 := by
          change (((F.roots.take slot).map liftSlot ++
            some (Fin.last r) :: (F.roots.drop (slot + a)).map liftSlot).count
            (some (Fin.last r))) = 1
          rw [List.count_append, List.count_cons,
            count_liftSlot_last, count_liftSlot_last]
          simp
        simp [hchildren, hroots]
    | cast j =>
        have hsum :
            (∑ parent : Fin (r + 1),
              (insertChildren F slot a parent).count (some j.castSucc)) =
              (∑ i : Fin r, (F.children i).count (some j)) +
                ((F.roots.drop slot).take a).count (some j) := by
          rw [Fin.sum_univ_castSucc]
          simp only [insertChildren, Fin.lastCases_castSucc, Fin.lastCases_last]
          simp only [count_liftSlot_castSucc]
        have hrootCount :
            (insertRoots F slot a).count (some j.castSucc) =
              (F.roots.take slot).count (some j) +
                (F.roots.drop (slot + a)).count (some j) := by
          change (((F.roots.take slot).map liftSlot ++
            some (Fin.last r) :: (F.roots.drop (slot + a)).map liftSlot).count
            (some j.castSucc)) = _
          rw [List.count_append, List.count_cons,
            count_liftSlot_castSucc, count_liftSlot_castSucc]
          have hne : Fin.last r ≠ j.castSucc := by
            intro h
            exact Fin.castSucc_ne_last j h.symm
          simp [hne]
        have hparts :
            F.roots.take slot ++ (F.roots.drop slot).take a ++
              F.roots.drop (slot + a) = F.roots := by
          have hdrop : F.roots.drop (slot + a) = (F.roots.drop slot).drop a := by
            rw [List.drop_drop]
          calc
            (F.roots.take slot ++ (F.roots.drop slot).take a) ++
                F.roots.drop (slot + a) =
              (F.roots.take slot ++ (F.roots.drop slot).take a) ++
                (F.roots.drop slot).drop a := by rw [hdrop]
            _ = F.roots.take slot ++
                ((F.roots.drop slot).take a ++ (F.roots.drop slot).drop a) :=
              List.append_assoc _ _ _
            _ = F.roots.take slot ++ F.roots.drop slot := by
              rw [List.take_append_drop]
            _ = F.roots := List.take_append_drop _ _
        have hpartsCount := congrArg (fun l => l.count (some j)) hparts
        simp only [List.count_append] at hpartsCount
        have hF := F.occurrence j
        rw [← hpartsCount] at hF
        rw [hsum, hrootCount]
        omega
  · intro hd
    constructor
    · intro parent
      induction parent using Fin.lastCases with
      | cast i =>
          simp only [insertChildren, Fin.lastCases_castSucc]
          intro hmem
          obtain ⟨old, hold, hEq⟩ := List.mem_map.mp hmem
          have hnone := (F.no_undamped_input hd).1 i
          cases old with
          | none => exact hnone hold
          | some c => simp [liftSlot] at hEq
      | last =>
          simp only [insertChildren, Fin.lastCases_last]
          intro hmem
          obtain ⟨old, hold, hEq⟩ := List.mem_map.mp hmem
          have hnone := (F.no_undamped_input hd).2
          have hroot : old ∈ F.roots := by
            have htake : old ∈ (F.roots.drop slot).take a := hold
            have hdrop : old ∈ F.roots.drop slot := List.mem_of_mem_take htake
            exact List.mem_of_mem_drop hdrop
          cases old with
          | none => exact hnone hroot
          | some c => simp [liftSlot] at hEq
    · intro hmem
      simp only [insertRoots, List.mem_append, List.mem_map, List.mem_cons] at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨old, hold, hEq⟩ := hmem
        have hnone := (F.no_undamped_input hd).2
        cases old with
        | none => exact hnone (List.mem_of_mem_take hold)
        | some c => simp [liftSlot] at hEq
      · rcases hmem with hmem | hmem
        · simp at hmem
        · obtain ⟨old, hold, hEq⟩ := hmem
          have hnone := (F.no_undamped_input hd).2
          cases old with
          | none => exact hnone (List.mem_of_mem_drop hold)
          | some c => simp [liftSlot] at hEq

end Hilbert16.MixedLayers
