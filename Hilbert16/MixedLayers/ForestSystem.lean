import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.MixedTrees.ExponentialConvolution
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedEventCoefficient
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Term
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Carleman
import Hilbert16.MixedLayers.CarlemanBasic
import Hilbert16.MixedLayers.ForestCosts
import Hilbert16.MixedLayers.ForestOps
import Hilbert16.MixedLayers.ForestSplit
import Hilbert16.MixedLayers.ForestTrees
import Hilbert16.MixedLayers.ForestValues
import Hilbert16.MixedLayers.Forests
import Hilbert16.MixedLayers.Pending.ConvolutionEntire
import Hilbert16.MixedLayers.Pending.ForestTreeBijective
import Hilbert16.MixedLayers.Pending.ForestTreeValue
/-!
# The forest values of a mixed scalar field

At one admitted point the ordered forests of the mixed field, with their
closed-form values, obey the latest-event recursion with the event rates of
the field Taylor coefficients, the damping `W` of the damped model, and the
bounded input as homogeneous start. Forests with one root slot are the free
input leaf (damped model) and the ordered trees.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

variable {S : MixedSpec}

theorem mixedForestSplit_symm_inl (k : ℕ) (u : {_u : Unit // S.damped = true}) :
    ((mixedForestSplit S).split k).symm (Sum.inl u) =
      ⟨0, MixedForest.leaves (k + 1) (Or.inl u.2)⟩ := rfl

theorem mixedForestSplit_symm_inr (k : ℕ) (slot : Fin (k + 1)) (e : MixedEventLabel S)
    (F : MixedForests S (k + e.2)) :
    ((mixedForestSplit S).split k).symm (Sum.inr ⟨slot, e, F⟩) =
      ⟨F.1 + 1, MixedForest.insert slot e F.2⟩ := rfl

theorem MixedForest.value_continuous {r k : ℕ} (F : MixedForest S r k) (L W : ℝ)
    (x : MixedCoefficientPoint S) : Continuous (F.value L W x) := by
  unfold MixedForest.value MixedForest.actions
  have hconv := (exponentialConvolution_entire r).continuousOn.comp_continuous
    (f := fun t : ℝ => ((fun j => ((F.cost j).1 : ℂ) + ((W : ℂ) / (L : ℂ)) * ((F.cost j).2 : ℂ)),
      ((L * t : ℝ) : ℂ)))
    (by fun_prop) (fun _ => mem_univ _)
  exact (continuous_const.mul (by fun_prop)).mul hconv

theorem exponentialConvolution_singleton (a M : ℂ) :
    exponentialConvolution [a] M = Complex.exp (-a * M) := rfl

theorem MixedForest.value_leaves (k : ℕ) (h : S.damped = true ∨ k = 0) (L W : ℝ) (hL : L ≠ 0)
    (x : MixedCoefficientPoint S) (t : ℝ) :
    (MixedForest.leaves (S := S) k h).value L W x t =
      ((Real.exp (-((if S.damped then W else 0) * t)) : ℂ) * x.2.2.1) ^ k := by
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  unfold MixedForest.value MixedForest.actions MixedForest.weight MixedForest.inputCount
  simp only [Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, zero_add, mul_one,
    List.ofFn_succ, List.ofFn_zero, exponentialConvolution_singleton]
  simp only [MixedForest.leaves, List.count_replicate_self, MixedForest.cost,
    MixedForest.homogeneousCost, List.map_replicate, List.sum_replicate, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, zero_mul, neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one]
  rcases h with h | h
  · simp only [h, if_true, mul_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    rw [mul_comm (x.2.2.1 ^ k)]
    congr 1
    push_cast [nsmul_eq_mul]
    field_simp
    ring_nf
  · subst h
    simp

/-- The forest values at one point, as a latest-event family. -/
def mixedForestValues (S : MixedSpec) {L W : ℝ} (hL : 0 < L) (hW : 0 ≤ W)
    (x : MixedCoefficientPoint S) : LatestEventValues (mixedForestSplit S) where
  rate := mixedEventRate S L W x
  damping := if S.damped then W else 0
  start := if S.damped then x.2.2.1 else 0
  value k F t := F.2.value L W x t
  damping_nonneg := by split_ifs <;> simp [hW]
  start_inputs h := by simp [h]
  rate_continuous e := by unfold mixedEventRate; fun_prop
  value_continuous k F := F.2.value_continuous L W x
  value_zero F t := by
    rcases F with ⟨_ | r, G⟩
    · rw [G.eq_leaves (Or.inr rfl)]
      simpa using MixedForest.value_leaves (S := S) 0 (Or.inr rfl) L W hL.ne' x t
    · exact G.no_event_of_no_root.elim
  value_leaf k u t := by
    rw [mixedForestSplit_symm_inl]
    simp only [u.2, if_true]
    simpa [u.2] using MixedForest.value_leaves (S := S) (k + 1) (Or.inl u.2) L W hL.ne' x t
  value_event k slot e F t ht := by
    rw [mixedForestSplit_symm_inr]
    exact MixedForest.value_insert slot e F.2 hL x ht

/-- Forests with one root slot: the free input leaf and the ordered trees. -/
theorem mixedForest_sum_one {L W : ℝ} (hL : 0 < L) (x : MixedCoefficientPoint S)
    (hs : Summable (fun F : MixedForests S 1 => F.2.value L W x 1)) :
    ∑' F : MixedForests S 1, F.2.value L W x 1 =
      (if S.damped then Complex.exp (-(W : ℂ)) * x.2.2.1 else 0) +
        ∑' T : OrderedMixedTree S, T.term (L : ℂ) (W : ℂ) x := by
  set E := Equiv.sigmaNatSucc (fun r => MixedForest S r 1)
  set f : MixedForests S 1 → ℂ := fun F => F.2.value L W x 1
  have hs' : Summable (f ∘ E.symm) := (E.symm.summable_iff).mpr hs
  rw [← E.symm.tsum_eq]
  change ∑' c, (f ∘ E.symm) c = _
  rw [Summable.tsum_sum (hs'.comp_injective Sum.inl_injective)
    (hs'.comp_injective Sum.inr_injective)]
  congr 1
  · by_cases hd : S.damped = true
    · have hu : ∀ G : MixedForest S 0 1, G = MixedForest.leaves 1 (Or.inl hd) := fun G =>
        G.eq_leaves (Or.inl hd)
      rw [tsum_eq_single (MixedForest.leaves 1 (Or.inl hd)) (fun G hG => (hG (hu G)).elim)]
      simp only [Function.comp, f, E, Equiv.sigmaNatSucc, Equiv.coe_fn_symm_mk, hd, if_true,
        Sum.elim_inl]
      rw [MixedForest.value_leaves 1 (Or.inl hd) L W hL.ne' x 1]
      simp [hd, Complex.ofReal_exp]
    · have he : IsEmpty (MixedForest S 0 1) := ⟨fun G => hd G.leaves_allowed⟩
      simp [hd]
  · have hb := mixedForest_toTree_bijective S
    rw [← (Equiv.ofBijective _ hb).tsum_eq]
    apply tsum_congr
    intro F
    simp only [Function.comp, f, E, Equiv.sigmaNatSucc, Equiv.coe_fn_symm_mk,
      Equiv.ofBijective_apply]
    exact F.2.value_one_eq_term L W x

end Hilbert16.MixedLayers
