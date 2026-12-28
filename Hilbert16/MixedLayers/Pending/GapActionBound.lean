import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.HomogeneousCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Gap actions of ordered mixed trees
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The real gap action `A + (W / L) B` of one gap of an ordered tree. -/
def treeGapAction {S : MixedSpec} (T : OrderedMixedTree S) (L W : ℝ)
    (gap : Fin (T.eventCount + 1)) : ℝ :=
  ((T.cost gap).1 : ℝ) + W / L * ((T.cost gap).2 : ℝ)

private def treeLeftEventAction {S : MixedSpec} (T : OrderedMixedTree S)
    (c : ℝ) (e : Fin T.eventCount) : ℝ :=
  ∑ j : Fin S.left.count,
    S.left.rate c j * (T.index e (Fin.castAdd S.right.count j) : ℝ)

private def treeRightEventAction {S : MixedSpec} (T : OrderedMixedTree S)
    (c : ℝ) (e : Fin T.eventCount) : ℝ :=
  ∑ j : Fin S.right.count,
    S.right.rate c j * (T.index e (Fin.natAdd S.left.count j) : ℝ)

private def treeGapLayerAction {S : MixedSpec} (T : OrderedMixedTree S)
    (c : ℝ) (gap : Fin (T.eventCount + 1)) : ℝ :=
  ∑ e : Fin T.eventCount,
    if gap.val ≤ e.val then treeLeftEventAction T c e else treeRightEventAction T c e

private theorem mixedLeftCost_action {S : MixedSpec} (T : OrderedMixedTree S)
    (c : ℝ) (e : Fin T.eventCount) :
    ((mixedLeftCost S false (T.index e) : ℚ) : ℝ) +
      c * ((mixedLeftCost S true (T.index e) : ℚ) : ℝ) = treeLeftEventAction T c e := by
  unfold mixedLeftCost treeLeftEventAction
  simp only [↓reduceIte, Rat.cast_sum, Rat.cast_mul]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp [MixedRateList.rate]
  ring_nf

private theorem mixedRightCost_action {S : MixedSpec} (T : OrderedMixedTree S)
    (c : ℝ) (e : Fin T.eventCount) :
    ((mixedRightCost S false (T.index e) : ℚ) : ℝ) +
      c * ((mixedRightCost S true (T.index e) : ℚ) : ℝ) = treeRightEventAction T c e := by
  unfold mixedRightCost treeRightEventAction
  simp only [↓reduceIte, Rat.cast_sum, Rat.cast_mul]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp [MixedRateList.rate]
  ring_nf

private theorem treeGapAction_decomp {S : MixedSpec} (T : OrderedMixedTree S)
    (L W : ℝ) (gap : Fin (T.eventCount + 1)) :
    treeGapAction T L W gap = treeGapLayerAction T (W / L) gap +
      if S.damped then (W / L) * (T.homogeneousCost gap : ℝ) else 0 := by
  let c : ℝ := W / L
  have hsum :
      ((∑ e : Fin T.eventCount, if gap.val ≤ e.val then
          mixedLeftCost S false (T.index e) else mixedRightCost S false (T.index e) : ℚ) : ℝ) +
        c * ((∑ e : Fin T.eventCount, if gap.val ≤ e.val then
          mixedLeftCost S true (T.index e) else mixedRightCost S true (T.index e) : ℚ) : ℝ) =
          treeGapLayerAction T c gap := by
    simp only [Rat.cast_sum]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    by_cases h : gap.val ≤ e.val
    · simp [h]
      exact mixedLeftCost_action T c e
    · simp [h]
      exact mixedRightCost_action T c e
  unfold treeGapAction OrderedMixedTree.cost
  simp only [Rat.cast_add, Rat.cast_sum]
  rw [← Rat.cast_sum, ← Rat.cast_sum]
  rw [mul_add, ← add_assoc, hsum]
  dsimp [c]
  by_cases hd : S.damped = true <;> simp [hd]

private theorem treeLeftEventAction_nonneg {S : MixedSpec} (T : OrderedMixedTree S)
    (c : ℝ) (hrl : ∀ j, 0 < S.left.rate c j) (e : Fin T.eventCount) :
    0 ≤ treeLeftEventAction T c e := by
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (le_of_lt (hrl j)) (Nat.cast_nonneg _)

private theorem treeRightEventAction_nonneg {S : MixedSpec} (T : OrderedMixedTree S)
    (c : ℝ) (hrr : ∀ j, 0 < S.right.rate c j) (e : Fin T.eventCount) :
    0 ≤ treeRightEventAction T c e := by
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (le_of_lt (hrr j)) (Nat.cast_nonneg _)

private theorem treeHomogeneousCost_nonneg {S : MixedSpec} (T : OrderedMixedTree S)
    (gap : Fin (T.eventCount + 1)) : 0 ≤ T.homogeneousCost gap := by
  unfold OrderedMixedTree.homogeneousCost
  apply add_nonneg
  · split_ifs <;> norm_num
  · apply Finset.sum_nonneg
    intro parent hp
    apply List.sum_nonneg
    intro child hc
    rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
    cases x with
    | none => simp only; exact ite_nonneg (by norm_num) (by norm_num)
    | some i => simp only; exact ite_nonneg (by norm_num) (by norm_num)

private theorem treeGapEventAction_fast {S : MixedSpec} (T : OrderedMixedTree S)
    (c : ℝ) (hrl : ∀ j, 0 < S.left.rate c j) (hrr : ∀ j, 0 < S.right.rate c j)
    (hfl : ∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate c j)
    (hfr : ∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate c j)
    (e : Fin T.eventCount) :
    S.fastLower / 2 ≤ treeLeftEventAction T c e + treeRightEventAction T c e := by
  rcases T.fast_event e with ⟨j, hj, hμ⟩ | ⟨j, hj, hμ⟩
  · have hμ' : (1 : ℝ) ≤ (T.index e (Fin.castAdd S.right.count j) : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hμ))
    have hterm : S.fastLower / 2 ≤
        S.left.rate c j * (T.index e (Fin.castAdd S.right.count j) : ℝ) := by
      have hmul : S.left.rate c j ≤
          S.left.rate c j * (T.index e (Fin.castAdd S.right.count j) : ℝ) := by
        calc
          S.left.rate c j = S.left.rate c j * 1 := by ring
          _ ≤ S.left.rate c j * (T.index e (Fin.castAdd S.right.count j) : ℝ) :=
            mul_le_mul_of_nonneg_left hμ' (le_of_lt (hrl j))
      exact (le_of_lt (hfl j hj)).trans hmul
    have hsum : S.left.rate c j * (T.index e (Fin.castAdd S.right.count j) : ℝ) ≤
        treeLeftEventAction T c e := by
      unfold treeLeftEventAction
      exact Finset.single_le_sum
        (f := fun i : Fin S.left.count =>
          S.left.rate c i * (T.index e (Fin.castAdd S.right.count i) : ℝ))
        (s := Finset.univ)
        (fun i hi => mul_nonneg (le_of_lt (hrl i))
          (Nat.cast_nonneg (T.index e (Fin.castAdd S.right.count i))))
        (Finset.mem_univ j)
    have hright := treeRightEventAction_nonneg T c hrr e
    linarith
  · have hμ' : (1 : ℝ) ≤ (T.index e (Fin.natAdd S.left.count j) : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hμ))
    have hterm : S.fastLower / 2 ≤
        S.right.rate c j * (T.index e (Fin.natAdd S.left.count j) : ℝ) := by
      have hmul : S.right.rate c j ≤
          S.right.rate c j * (T.index e (Fin.natAdd S.left.count j) : ℝ) := by
        calc
          S.right.rate c j = S.right.rate c j * 1 := by ring
          _ ≤ S.right.rate c j * (T.index e (Fin.natAdd S.left.count j) : ℝ) :=
            mul_le_mul_of_nonneg_left hμ' (le_of_lt (hrr j))
      exact (le_of_lt (hfr j hj)).trans hmul
    have hsum : S.right.rate c j * (T.index e (Fin.natAdd S.left.count j) : ℝ) ≤
        treeRightEventAction T c e := by
      unfold treeRightEventAction
      exact Finset.single_le_sum
        (f := fun i : Fin S.right.count =>
          S.right.rate c i * (T.index e (Fin.natAdd S.left.count i) : ℝ))
        (s := Finset.univ)
        (fun i hi => mul_nonneg (le_of_lt (hrr i))
          (Nat.cast_nonneg (T.index e (Fin.natAdd S.left.count i))))
        (Finset.mem_univ j)
    have hleft := treeLeftEventAction_nonneg T c hrl e
    linarith

private theorem treeGapEventInterval_card (n : ℕ) (k j : Fin (n + 1)) :
    (Finset.univ.filter (fun e : Fin n => k.val ≤ e.val ∧ e.val < j.val)).card =
      j.val - k.val := by
  classical
  calc
    (Finset.univ.filter (fun e : Fin n => k.val ≤ e.val ∧ e.val < j.val)).card =
        (Finset.Ico k.val j.val).card := by
      apply Finset.card_bij (fun e _ => e.val)
      · intro e he
        simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        exact he
      · intro e he e' he' hv
        exact Fin.ext hv
      · intro m hm
        have hjn : j.val ≤ n := by omega
        have hm_lt : m < n := lt_of_lt_of_le (Finset.mem_Ico.mp hm).2 hjn
        refine ⟨⟨m, hm_lt⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Finset.mem_Ico.mp hm
    _ = j.val - k.val := by simp

/- Proof sketch. For an event `e` put `A e = ∑ i, S.left.rate (W/L) i * μ` over the left
coordinates and `B e` likewise on the right; `mixedLeftCost S false μ + (W/L) * mixedLeftCost S true μ = A e`
after `push_cast` and `MixedRateList.rate` (`Finset.sum_add_distrib`, `Finset.mul_sum`). Then
`treeGapAction T L W g = ∑ e, (if g ≤ e then A e else B e) + (if S.damped then (W/L) * homogeneousCost g else 0)`.
All rates are positive, `μ ≥ 0`, `W/L > 0` and `homogeneousCost ≥ 0` (sum of `0/1` terms), so every
action is nonnegative. A fast event has `A e ≥ fastLower / 2` or `B e ≥ fastLower / 2` (`T.fast_event`:
one fast coordinate has `μ ≥ 1` and rate `> fastLower / 2`, the others are `≥ 0`). For `k < j`, every
event `e` with `k ≤ e < j` contributes `A e` to gap `k` and `B e` to gap `j`, so the two actions add to at
least `∑_{k ≤ e < j} (A e + B e) ≥ (j - k) * fastLower / 2`; drop the other (nonnegative) terms. -/
/-- Gap actions are nonnegative, and two of them add to at least half the fast
lower bound per event between them. -/
theorem treeGapAction_bounds {S : MixedSpec} (T : OrderedMixedTree S) {L W : ℝ}
    (hL : 0 < L) (hW : 0 < W)
    (hrl : ∀ j, 0 < S.left.rate (W / L) j) (hrr : ∀ j, 0 < S.right.rate (W / L) j)
    (hfl : ∀ j ∈ S.left.fast, S.fastLower / 2 < S.left.rate (W / L) j)
    (hfr : ∀ j ∈ S.right.fast, S.fastLower / 2 < S.right.rate (W / L) j) :
    (∀ g, 0 ≤ treeGapAction T L W g) ∧
      ∀ k j : Fin (T.eventCount + 1), k < j →
        (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (S.fastLower / 2) ≤
          treeGapAction T L W k + treeGapAction T L W j := by
  classical
  let c : ℝ := W / L
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos hW hL
  have hleft (e : Fin T.eventCount) : 0 ≤ treeLeftEventAction T c e :=
    treeLeftEventAction_nonneg T c (by simpa [c] using hrl) e
  have hright (e : Fin T.eventCount) : 0 ≤ treeRightEventAction T c e :=
    treeRightEventAction_nonneg T c (by simpa [c] using hrr) e
  have hhom (g : Fin (T.eventCount + 1)) :
      0 ≤ if S.damped = true then c * (T.homogeneousCost g : ℝ) else 0 := by
    by_cases hd : S.damped = true
    · simpa [hd] using
        (mul_nonneg hc.le (by exact_mod_cast treeHomogeneousCost_nonneg T g))
    · simp [hd]
  refine ⟨?_, ?_⟩
  · intro g
    rw [treeGapAction_decomp]
    have hlayer : 0 ≤ treeGapLayerAction T c g := by
      apply Finset.sum_nonneg
      intro e he
      split_ifs
      · exact hleft e
      · exact hright e
    exact add_nonneg hlayer (hhom g)
  · intro k j hkj
    let pred : Fin T.eventCount → Prop := fun e => k.val ≤ e.val ∧ e.val < j.val
    let q : Fin T.eventCount → ℝ := fun e =>
      (if k.val ≤ e.val then treeLeftEventAction T c e else treeRightEventAction T c e) +
        (if j.val ≤ e.val then treeLeftEventAction T c e else treeRightEventAction T c e)
    let H : Fin (T.eventCount + 1) → ℝ := fun g =>
      if S.damped = true then c * (T.homogeneousCost g : ℝ) else 0
    have hpoint (e : Fin T.eventCount) :
        (if k.val ≤ e.val then treeLeftEventAction T c e else treeRightEventAction T c e) +
            (if j.val ≤ e.val then treeLeftEventAction T c e else treeRightEventAction T c e) ≥
          if pred e then S.fastLower / 2 else 0 := by
      by_cases hk : k.val ≤ e.val
      · by_cases hj : j.val ≤ e.val
        · have hA := hleft e
          have he : ¬ e.val < j.val := by omega
          simp [pred, hk, hj, he]
          linarith
        · have he : e.val < j.val := by omega
          have hfast := treeGapEventAction_fast T c
            (by simpa [c] using hrl) (by simpa [c] using hrr)
            (by simpa [c] using hfl) (by simpa [c] using hfr) e
          simpa [pred, hk, hj, he] using hfast
      · have hj : ¬ j.val ≤ e.val := by omega
        have hB := hright e
        simp [pred, hk, hj]
        linarith
    have hcount :
        (Finset.univ.filter pred).card = j.val - k.val := by
      exact treeGapEventInterval_card T.eventCount k j
    have hindicator :
        (∑ e : Fin T.eventCount, if pred e then S.fastLower / 2 else 0) =
          ((j.val - k.val : ℕ) : ℝ) * (S.fastLower / 2) := by
      calc
        _ = ∑ e : Fin T.eventCount,
            (S.fastLower / 2) * (if pred e then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro e he
          by_cases hp : pred e <;> simp [hp]
        _ = (S.fastLower / 2) *
            ∑ e : Fin T.eventCount, if pred e then 1 else 0 := by
          rw [Finset.mul_sum]
        _ = (S.fastLower / 2) * ((Finset.univ.filter pred).card : ℝ) := by
          congr 1
          simpa using (Finset.natCast_card_filter pred Finset.univ).symm
        _ = ((j.val - k.val : ℕ) : ℝ) * (S.fastLower / 2) := by
          rw [hcount]
          ring
    have hsumLower :
        (∑ e : Fin T.eventCount, if pred e then S.fastLower / 2 else 0) ≤
          ∑ e : Fin T.eventCount, q e := by
      apply Finset.sum_le_sum
      intro e he
      exact hpoint e
    have hsumEq :
        (∑ e : Fin T.eventCount, q e) =
          treeGapLayerAction T c k + treeGapLayerAction T c j := by
      simp [q, treeGapLayerAction, Finset.sum_add_distrib]
    have hmain :
        ((j.val - k.val : ℕ) : ℝ) * (S.fastLower / 2) ≤
          treeGapLayerAction T c k + treeGapLayerAction T c j := by
      calc
        _ = ∑ e : Fin T.eventCount, if pred e then S.fastLower / 2 else 0 :=
          hindicator.symm
        _ ≤ ∑ e : Fin T.eventCount, q e := hsumLower
        _ = treeGapLayerAction T c k + treeGapLayerAction T c j := hsumEq
    have hwithHom :
        ((j.val - k.val : ℕ) : ℝ) * (S.fastLower / 2) ≤
          (treeGapLayerAction T c k + H k) + (treeGapLayerAction T c j + H j) := by
      linarith [hmain, hhom k, hhom j]
    have hsub :
        (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) = ((j.val - k.val : ℕ) : ℝ) := by
      symm
      exact Nat.cast_sub (by omega)
    calc
      (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) * (S.fastLower / 2) =
          ((j.val - k.val : ℕ) : ℝ) * (S.fastLower / 2) := by rw [hsub]
      _ ≤ (treeGapLayerAction T c k + H k) + (treeGapLayerAction T c j + H j) := hwithHom
      _ = treeGapAction T L W k + treeGapAction T L W j := by
        rw [treeGapAction_decomp, treeGapAction_decomp]

end Hilbert16.MixedLayers
