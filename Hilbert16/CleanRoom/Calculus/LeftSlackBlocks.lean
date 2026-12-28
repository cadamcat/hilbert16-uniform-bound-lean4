import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FreeRuleData
/-! # Height blocks of a signature

Two nodes of a flag sequence have the same height when each scale lies below a fixed iterated exponential of the other.
This is an equivalence. A dependent node has the height of every node up to its leading child: the later scales lie
below the earlier ones, and the logarithm of the dependent scale is a combination of scales from the leading child on,
with converging backgrounds. A saturated sequence puts the dependent nodes of a height block before its free ones.
So when a saturated sequence exists, a dependent node followed by a free one has only free nodes up to its leading
child: the signature has the block shape.
Source: `02-flags.tex:17–71,305–320`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LeftSlack

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

theorem sameHeight_symm {A : FlagSequence F} {i j : Fin m} (h : SameHeight A i j) : SameHeight A j i :=
  ⟨h.2, h.1⟩

theorem sameHeight_trans {A : FlagSequence F} {i j l : Fin m} (h₁ : SameHeight A i j) (h₂ : SameHeight A j l) :
    SameHeight A i l := by
  obtain ⟨⟨N₁, e₁⟩, ⟨M₁, f₁⟩⟩ := h₁
  obtain ⟨⟨N₂, e₂⟩, ⟨M₂, f₂⟩⟩ := h₂
  refine ⟨⟨N₁ + N₂, (e₁.and e₂).mono fun q h => ?_⟩, ⟨M₂ + M₁, (f₂.and f₁).mono fun q h => ?_⟩⟩
  · calc A.scale q i ≤ Real.exp^[N₁] (A.scale q j) := h.1
      _ ≤ Real.exp^[N₁] (Real.exp^[N₂] (A.scale q l)) := (Real.exp_monotone.iterate N₁) h.2
      _ = Real.exp^[N₁ + N₂] (A.scale q l) := (Function.iterate_add_apply _ _ _ _).symm
  · calc A.scale q l ≤ Real.exp^[M₂] (A.scale q j) := h.1
      _ ≤ Real.exp^[M₂] (Real.exp^[M₁] (A.scale q i)) := (Real.exp_monotone.iterate M₂) h.2
      _ = Real.exp^[M₂ + M₁] (A.scale q i) := (Function.iterate_add_apply _ _ _ _).symm

/-- A later scale lies eventually below an earlier one. -/
theorem scale_le_of_lt (A : FlagSequence F) {i j : Fin m} (lt : i < j) : ∀ᶠ q in atTop, A.scale q j ≤ A.scale q i := by
  filter_upwards [(A.hierarchy i j lt).eventually (eventually_le_nhds zero_lt_one)] with q h
  exact (div_le_one (A.positive q i)).mp h

/-- A dependent node has the height of every node up to its leading child. -/
theorem sameHeight_of_leading (A : FlagSequence F) {d s x : Fin m} (lead : LeadingChild F d s) (lt : d < x)
    (le : x ≤ s) : SameHeight A d x := by
  refine ⟨⟨2, ?_⟩, ⟨0, (scale_le_of_lt A lt).mono fun q h => h⟩⟩
  obtain ⟨dependent, _, _, zero⟩ := lead
  have below : ∀ᶠ q in atTop, ∀ j : Fin m, x ≤ j → A.scale q j ≤ A.scale q x := by
    rw [eventually_all]
    intro j
    by_cases hj : x ≤ j
    · rcases hj.lt_or_eq with h | h
      · exact (scale_le_of_lt A h).mono fun q h' _ => h'
      · subst h
        exact Eventually.of_forall fun q _ => le_rfl
    · exact Eventually.of_forall fun q h => (hj h).elim
  set S := ∑ j, |F.coefficient d j|
  have limit := (continuous_apply d).continuousAt.tendsto.comp A.background_converges
  have bounded : ∀ᶠ q in atTop, |A.background q d| ≤ |A.backgroundLimit d| + 1 := by
    filter_upwards [limit.eventually (Metric.ball_mem_nhds _ zero_lt_one)] with q h
    have h' : |A.background q d - A.backgroundLimit d| < 1 := by
      simpa [Real.dist_eq] using h
    have := abs_sub_abs_le_abs_sub (A.background q d) (A.backgroundLimit d)
    linarith
  set B := |A.backgroundLimit d| + 1
  have large : ∀ᶠ q in atTop, 2 * (S + B + 1) ≤ A.scale q x := (A.diverges x).eventually_ge_atTop _
  filter_upwards [below, bounded, large] with q low bg big
  have Spos : 0 ≤ S := Finset.sum_nonneg fun j _ => abs_nonneg _
  have xpos := A.positive q x
  have sum : ∑ j, F.coefficient d j * A.scale q j ≤ S * A.scale q x := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j < s
    · rw [zero j hj, zero_mul]
      exact mul_nonneg (abs_nonneg _) xpos.le
    · have xj : x ≤ j := le.trans (not_lt.mp hj)
      calc F.coefficient d j * A.scale q j ≤ |F.coefficient d j| * A.scale q j :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (A.positive q j).le
        _ ≤ |F.coefficient d j| * A.scale q x := mul_le_mul_of_nonneg_left (low j xj) (abs_nonneg _)
  have logBound : Real.log (A.scale q d) ≤ Real.exp (A.scale q x) := by
    rw [A.exact_dependency q d dependent]
    have quad := Real.quadratic_le_exp_of_nonneg xpos.le
    have bgle : A.background q d ≤ B := (le_abs_self _).trans bg
    have Bpos : 1 ≤ B := by simp only [B]; linarith [abs_nonneg (A.backgroundLimit d)]
    have x1 : 1 ≤ A.scale q x := by linarith
    have h1 : A.scale q x * (S + B + 1) ≤ A.scale q x ^ 2 / 2 := by nlinarith
    have h2 : S * A.scale q x + B ≤ A.scale q x * (S + B + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr x1) (show (0 : ℝ) ≤ B by linarith)]
    linarith
  calc A.scale q d = Real.exp (Real.log (A.scale q d)) := (Real.exp_log (A.positive q d)).symm
    _ ≤ Real.exp (Real.exp (A.scale q x)) := Real.exp_le_exp.mpr logBound
    _ = Real.exp^[2] (A.scale q x) := rfl

/-- The block shape of a signature: a dependent node followed by a free one has only free nodes up to its leading
child. -/
def BlockShape (F : FlagSignature m k) : Prop :=
  ∀ d e s j : Fin m, d ∉ Set.range F.freeNode → e.val = d.val + 1 → e ∈ Set.range F.freeNode → LeadingChild F d s →
    e ≤ j → j ≤ s → j ∈ Set.range F.freeNode

/-- A saturated sequence gives the block shape of its signature. -/
theorem blockShape_of_saturated {A : FlagSequence F} (saturated : Saturated A) : BlockShape F := by
  intro d e s j _ next free lead ej js
  by_contra dependent
  have de : d < e := Fin.lt_def.mpr (by omega)
  have dj : d < j := lt_of_lt_of_le de ej
  have es : e ≤ s := ej.trans js
  have same : SameHeight A j e :=
    sameHeight_trans (sameHeight_symm (sameHeight_of_leading A lead dj js)) (sameHeight_of_leading A lead de es)
  have order := (saturated.2 j e dependent free same).1
  exact absurd ej (not_le.mpr order)

#print axioms sameHeight_of_leading
#print axioms blockShape_of_saturated

end Hilbert16.CleanRoom.LeftSlack
