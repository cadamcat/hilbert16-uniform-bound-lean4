import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCost
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.SmallCostDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- A left intercept action is a sum of nonnegative products, so it is nonnegative. -/
private lemma mixedSmall_leftCost_nonneg {S : MixedSpec} (R : MixedSmallRateData S)
    (μ : MixedFastIndex S) : (0 : ℝ) ≤ (mixedLeftCost S false μ : ℝ) := by
  rw [mixedLeftCost]
  push_cast
  exact Finset.sum_nonneg fun j _ => mul_nonneg (R.left_nonnegative j) (by positivity)

/-- A right intercept action is a sum of nonnegative products, so it is nonnegative. -/
private lemma mixedSmall_rightCost_nonneg {S : MixedSpec} (R : MixedSmallRateData S)
    (μ : MixedFastIndex S) : (0 : ℝ) ≤ (mixedRightCost S false μ : ℝ) := by
  rw [mixedRightCost]
  push_cast
  exact Finset.sum_nonneg fun j _ => mul_nonneg (R.right_nonnegative j) (by positivity)

/-- The left and right intercept actions of one event together pay its designated fast
factor, which carries a positive exponent. -/
private lemma mixedSmall_event_action_ge {S : MixedSpec} (R : MixedSmallRateData S)
    (μ : MixedFastIndex S)
    (hfast : (∃ j ∈ S.left.fast, 0 < μ (Fin.castAdd S.right.count j)) ∨
      ∃ j ∈ S.right.fast, 0 < μ (Fin.natAdd S.left.count j)) :
    S.fastLower ≤ (mixedLeftCost S false μ : ℝ) + (mixedRightCost S false μ : ℝ) := by
  have hLcast : (mixedLeftCost S false μ : ℝ) = ∑ j : Fin S.left.count,
      (S.left.intercept j : ℝ) * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ) := by
    rw [mixedLeftCost]
    push_cast
    rfl
  have hRcast : (mixedRightCost S false μ : ℝ) = ∑ j : Fin S.right.count,
      (S.right.intercept j : ℝ) * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ) := by
    rw [mixedRightCost]
    push_cast
    rfl
  have hLnn : ∀ j : Fin S.left.count,
      (0 : ℝ) ≤ (S.left.intercept j : ℝ) * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ) :=
    fun j => mul_nonneg (R.left_nonnegative j) (by positivity)
  have hRnn : ∀ j : Fin S.right.count,
      (0 : ℝ) ≤ (S.right.intercept j : ℝ) * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ) :=
    fun j => mul_nonneg (R.right_nonnegative j) (by positivity)
  rcases hfast with ⟨j, hj, hpos⟩ | ⟨j, hj, hpos⟩
  · have hge : (1 : ℝ) ≤ ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ) := by
      exact_mod_cast hpos
    have hstep : S.fastLower ≤
        (S.left.intercept j : ℝ) * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ) := by
      calc S.fastLower ≤ (S.left.intercept j : ℝ) * 1 := by
            rw [mul_one]
            exact R.left_fast j hj
        _ ≤ (S.left.intercept j : ℝ) * ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hge (R.left_nonnegative j)
    have hsingle : (S.left.intercept j : ℝ) *
        ((μ (Fin.castAdd S.right.count j) : ℕ) : ℝ) ≤ (mixedLeftCost S false μ : ℝ) := by
      rw [hLcast]
      exact Finset.single_le_sum (f := fun i : Fin S.left.count =>
        (S.left.intercept i : ℝ) * ((μ (Fin.castAdd S.right.count i) : ℕ) : ℝ))
        (fun i _ => hLnn i) (Finset.mem_univ j)
    have hR : (0 : ℝ) ≤ (mixedRightCost S false μ : ℝ) := mixedSmall_rightCost_nonneg R μ
    linarith
  · have hge : (1 : ℝ) ≤ ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ) := by
      exact_mod_cast hpos
    have hstep : S.fastLower ≤
        (S.right.intercept j : ℝ) * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ) := by
      calc S.fastLower ≤ (S.right.intercept j : ℝ) * 1 := by
            rw [mul_one]
            exact R.right_fast j hj
        _ ≤ (S.right.intercept j : ℝ) * ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left hge (R.right_nonnegative j)
    have hsingle : (S.right.intercept j : ℝ) *
        ((μ (Fin.natAdd S.left.count j) : ℕ) : ℝ) ≤ (mixedRightCost S false μ : ℝ) := by
      rw [hRcast]
      exact Finset.single_le_sum (f := fun i : Fin S.right.count =>
        (S.right.intercept i : ℝ) * ((μ (Fin.natAdd S.left.count i) : ℕ) : ℝ))
        (fun i _ => hRnn i) (Finset.mem_univ j)
    have hL : (0 : ℝ) ≤ (mixedLeftCost S false μ : ℝ) := mixedSmall_leftCost_nonneg R μ
    linarith

/-- Source: `08-mixed.tex:326–358,529–531`.

At slope zero the homogeneous contribution vanishes. Write each main cost as the sum of left event intercept actions before its event and right actions after it. All are nonnegative. Between two gaps each event contributes its left plus right action, at least fastLower by fast_event and R.left_fast/right_fast. Sum over the interval. This generalizes the strict-rate proof, allowing zero slow intercepts. Constants: the exact S.fastLower, with nonnegative all-generator intercepts; no assumption that every limiting rate is positive. -/
theorem mixedSmall_mainCost_bounds {S : MixedSpec} (R : MixedSmallRateData S)
    (T : OrderedMixedTree S) :
    (∀ g, 0 ≤ mixedMainCost T.cost 0 g) ∧
    ∀ g g' : Fin (T.eventCount + 1), S.fastLower * |(g : ℝ) - (g' : ℝ)| ≤
      mixedMainCost T.cost 0 g + mixedMainCost T.cost 0 g'  := by
  have hmain : ∀ g : Fin (T.eventCount + 1),
      mixedMainCost T.cost 0 g = ((T.cost g).1 : ℝ) := by
    intro g
    simp [mixedMainCost]
  have hcost : ∀ g : Fin (T.eventCount + 1),
      ((T.cost g).1 : ℝ) = ∑ p : Fin T.eventCount,
        (if g.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
          else (mixedRightCost S false (T.index p) : ℝ)) := by
    intro g
    have h : (T.cost g).1 = ∑ p : Fin T.eventCount,
        (if g.val ≤ p.val then mixedLeftCost S false (T.index p)
          else mixedRightCost S false (T.index p)) := rfl
    rw [h]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> rfl
  constructor
  · intro g
    rw [hmain g, hcost g]
    refine Finset.sum_nonneg fun p _ => ?_
    split_ifs with h
    · exact mixedSmall_leftCost_nonneg R (T.index p)
    · exact mixedSmall_rightCost_nonneg R (T.index p)
  · intro g g'
    rw [hmain g, hmain g']
    have key : ∀ (g g' : Fin (T.eventCount + 1)), g.val ≤ g'.val →
        S.fastLower * ((g' : ℝ) - (g : ℝ)) ≤
          ((T.cost g).1 : ℝ) + ((T.cost g').1 : ℝ) := by
      intro g g' hle
      obtain ⟨d, hd⟩ : ∃ d : ℕ, d = g'.val - g.val := ⟨_, rfl⟩
      have hterm : ∀ p : Fin T.eventCount, g.val ≤ p.val → p.val < g'.val →
          S.fastLower ≤
            (if g.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
              else (mixedRightCost S false (T.index p) : ℝ)) +
            (if g'.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
              else (mixedRightCost S false (T.index p) : ℝ)) := by
        intro p h1 h2
        have h2' : ¬ g'.val ≤ p.val := by omega
        rw [ite_eq_left h1, ite_eq_right h2']
        exact mixedSmall_event_action_ge R (T.index p) (T.fast_event p)
      have hnn : ∀ p : Fin T.eventCount,
          (0 : ℝ) ≤
            (if g.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
              else (mixedRightCost S false (T.index p) : ℝ)) +
            (if g'.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
              else (mixedRightCost S false (T.index p) : ℝ)) := by
        intro p
        split_ifs with h1 h2
        · exact add_nonneg (mixedSmall_leftCost_nonneg R _) (mixedSmall_leftCost_nonneg R _)
        · exact add_nonneg (mixedSmall_leftCost_nonneg R _) (mixedSmall_rightCost_nonneg R _)
        · exact add_nonneg (mixedSmall_rightCost_nonneg R _) (mixedSmall_leftCost_nonneg R _)
        · exact add_nonneg (mixedSmall_rightCost_nonneg R _) (mixedSmall_rightCost_nonneg R _)
      let φ : Fin d → Fin T.eventCount := fun k =>
        ⟨g.val + k.val, by
          have hk : k.val < d := k.isLt
          have hge : g'.val ≤ T.eventCount := by
            have := g'.isLt
            omega
          omega⟩
      have hφinj : Function.Injective φ := by
        intro a b hab
        have hv : g.val + a.val = g.val + b.val := by
          have := congrArg Fin.val hab
          simpa [φ] using this
        exact Fin.ext (by omega)
      have hφ1 : ∀ k : Fin d, g.val ≤ (φ k).val := fun k => Nat.le_add_right _ _
      have hφ2 : ∀ k : Fin d, (φ k).val < g'.val := by
        intro k
        have hk : k.val < d := k.isLt
        simp only [φ]
        omega
      have hdval : ((g' : ℝ) - (g : ℝ)) = (d : ℝ) := by
        have h1 : ((g' : ℝ) - (g : ℝ)) = ((g'.val : ℝ) - (g.val : ℝ)) := by
          ring
        rw [h1, ← Nat.cast_sub hle, ← hd]
      calc S.fastLower * ((g' : ℝ) - (g : ℝ))
          = (d : ℝ) * S.fastLower := by
            rw [hdval]
            ring
        _ = ∑ _k : Fin d, S.fastLower := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ k : Fin d,
              ((if g.val ≤ (φ k).val then (mixedLeftCost S false (T.index (φ k)) : ℝ)
                else (mixedRightCost S false (T.index (φ k)) : ℝ)) +
              (if g'.val ≤ (φ k).val then (mixedLeftCost S false (T.index (φ k)) : ℝ)
                else (mixedRightCost S false (T.index (φ k)) : ℝ))) :=
            Finset.sum_le_sum fun k _ => hterm (φ k) (hφ1 k) (hφ2 k)
        _ = ∑ p ∈ Finset.image φ (Finset.univ : Finset (Fin d)),
              ((if g.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
                else (mixedRightCost S false (T.index p) : ℝ)) +
              (if g'.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
                else (mixedRightCost S false (T.index p) : ℝ))) :=
            (Finset.sum_image (f := fun p : Fin T.eventCount =>
              ((if g.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
                else (mixedRightCost S false (T.index p) : ℝ)) +
              (if g'.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
                else (mixedRightCost S false (T.index p) : ℝ))))
              (fun a _ b _ hab => hφinj hab)).symm
        _ ≤ ∑ p : Fin T.eventCount,
              ((if g.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
                else (mixedRightCost S false (T.index p) : ℝ)) +
              (if g'.val ≤ p.val then (mixedLeftCost S false (T.index p) : ℝ)
                else (mixedRightCost S false (T.index p) : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun p _ _ => hnn p)
        _ = ((T.cost g).1 : ℝ) + ((T.cost g').1 : ℝ) := by
            rw [hcost g, hcost g', Finset.sum_add_distrib]
    rcases le_total g.val g'.val with hle | hle
    · have hle' : (g : ℝ) ≤ (g' : ℝ) := by exact_mod_cast hle
      have habs : |(g : ℝ) - (g' : ℝ)| = (g' : ℝ) - (g : ℝ) := by
        rw [abs_of_nonpos (by linarith), neg_sub]
      rw [habs]
      exact key g g' hle
    · have hle' : (g' : ℝ) ≤ (g : ℝ) := by exact_mod_cast hle
      have habs : |(g : ℝ) - (g' : ℝ)| = (g : ℝ) - (g' : ℝ) :=
        abs_of_nonneg (by linarith)
      rw [habs]
      have hk := key g' g hle
      linarith

end Hilbert16.MixedLayers
