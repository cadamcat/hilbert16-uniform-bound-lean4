import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedMainCharges
import Hilbert16.Blueprint.Elimination.MixedTrees.Cost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Elimination.MixedTrees.OrderedMixedTree
import Hilbert16.Blueprint.Elimination.MixedTrees.Weight
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ContourBase
import Hilbert16.MixedLayers.Pending.FastRecipeJetEnvelope
import Hilbert16.MixedLayers.Pending.SmallRecipeSummable
import Hilbert16.MixedLayers.RecipeDerivative
import Hilbert16.MixedLayers.SeparatedRecipe
import Hilbert16.MixedLayers.SmallActualDefs
import Hilbert16.MixedLayers.SmallChargeDefs
import Hilbert16.MixedLayers.SmallFactorialDefs
import Hilbert16.MixedLayers.SmallPreChartData
import Hilbert16.MixedLayers.SmallResidueDefs
import Hilbert16.MixedLayers.TerminalRecipe
import Hilbert16.MixedLayers.Weighted.Pending.RecipeSeriesCoeff
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.TaylorGerm
noncomputable section

namespace Hilbert16.MixedLayers.SmallTerminalLeaf

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

private theorem index_flagConstant_zero : flagConstant (b := b) m (fun _ => (0 : ℂ)) = 0 := by
  unfold flagConstant ordinaryGermAt
  rw [dif_pos analyticAt_const]
  exact map_zero _

theorem jet_coeff_zero {eN hN qN : ℕ}
    (layout : Space a ≃L[ℝ] MixedArguments eN hN qN) (word : List (Fin a))
    (R : MixedTerminalRecipe a) (sign : Bool) (p : ℕ)
    (h : ∀ xb oL oW, R.coefficient sign (p / 11 ^ word.length) xb oL oW = 0) :
    ∀ xb oL oW, (mixedRecipeJet layout word R).coefficient sign p xb oL oW = 0 := by
  induction word generalizing p with
  | nil =>
      intro xb oL oW
      simpa [mixedRecipeJet] using h xb oL oW
  | cons j rest ih =>
      intro xb oL oW
      have hdiv : (p / 11) / 11 ^ rest.length = p / 11 ^ (rest.length + 1) := by
        rw [Nat.pow_succ']
        exact Nat.div_div_eq_div_mul p 11 (11 ^ rest.length)
      have hrest : ∀ xb oL oW,
          R.coefficient sign ((p / 11) / 11 ^ rest.length) xb oL oW = 0 := by
        intro xb oL oW
        simpa [hdiv] using h xb oL oW
      have hinner := ih (p / 11) hrest
      rw [mixedRecipeJet]
      simp only [mixedRecipeDerivative]
      by_cases hp : p % 11 = 0
      · simp only [hp, ite_true]
        have hfun : (fun y =>
            (mixedRecipeJet layout rest R).coefficient sign (p / 11) y oL oW) =
            fun _ => (0 : ℂ) := by
          funext y
          exact hinner y oL oW
        have hLfun : (fun s : ℝ =>
            (mixedRecipeJet layout rest R).coefficient sign (p / 11) xb s oW) =
            fun _ => (0 : ℂ) := by
          funext s
          exact hinner xb s oW
        have hWfun : (fun s : ℝ =>
            (mixedRecipeJet layout rest R).coefficient sign (p / 11) xb oL s) =
            fun _ => (0 : ℂ) := by
          funext s
          exact hinner xb oL s
        rw [hfun, hLfun, hWfun]
        simp
      · simp only [hp, ite_false]
        rw [hinner xb oL oW]
        simp

theorem term_of_zero_coeff (ρ : MixedTerminalRecipe a)
    (A : PrimitiveFlagMap (.mixed S C) D) (sign : Bool) (p : ℕ)
    (h : ∀ xb oL oW, ρ.coefficient sign p xb oL oW = 0) :
    mixedTerm ρ A sign p = 0 := by
  have hfun : mixedTermFunction ρ A sign p = fun _ => (0 : ℂ) := by
    funext t
    simp [mixedTermFunction, h]
  rw [mixedTerm, hfun, index_flagConstant_zero, zero_mul]


/-- Nonzero separated coefficients satisfy the finite clock and lower Laurent bounds. -/
theorem residue_supported {G : MixedTreeCoefficients S} (I : MixedSmallInputs G)
    (ν : ℝ) (hν : 0 ≤ ν) (B : ℚ) (l : ℕ) (e : ℤ)
    (hne : ¬ ∀ x, mixedTreeSeparatedSum (S := S) 0 ν B l e x = 0) :
    l < mixedSmallClusterBound S ν ∧ 0 ≤ e + (mixedSmallInverseShift S ν : ℤ) ∧
      ∃ m' : ℕ, B = mixedSmallSlopeIndex S ν m' := by
  classical
  have sum_zero (hz : ∀ T : OrderedMixedTree S, mixedSeparatedCoefficient T.cost 0 ν B l e = 0) :
      ∀ x, mixedTreeSeparatedSum (S := S) 0 ν B l e x = 0 := by
    intro x
    unfold mixedTreeSeparatedSum
    exact (tsum_congr fun T => by simp [hz T]).trans tsum_zero
  have hl : l < mixedSmallClusterBound S ν := by
    by_contra h
    exact hne (sum_zero fun T => (I.components.orders.clock_zero ν hν T B l (by omega)).1 e)
  have he : 0 ≤ e + (mixedSmallInverseShift S ν : ℤ) := by
    by_contra h
    exact hne (sum_zero fun T => I.components.orders.laurent_zero ν hν T B l e (by omega))
  obtain ⟨x, hx⟩ := not_forall.mp hne
  exact ⟨hl, he, I.charges.supported ν hν B l e x hx⟩

private theorem grouped_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N B : ℕ) :
    ∑ q ∈ Finset.range (N * B), f q =
      ∑ p ∈ Finset.range N, ∑ r ∈ Finset.range B, f (B * p + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show (N + 1) * B = N * B + B by ring, Finset.sum_range_add, ih,
      Finset.sum_range_succ (fun p => ∑ r ∈ Finset.range B, f (B * p + r)) N, mul_comm N B]

open Classical in
/-- A finite-support sum can discard entire blocks whose sums vanish. -/
theorem finsum_group_select {M : Type*} [AddCommMonoid M] (f : ℕ → M) (B : ℕ) (hB : 0 < B)
    (hfin : (Function.support f).Finite) (sel : ℕ → Prop)
    (hblock : ∀ p, ¬ sel p → ∑ r ∈ Finset.range B, f (B * p + r) = 0) :
    (∑ᶠ q, f q) = ∑ᶠ q, if sel (q / B) then f q else 0 := by
  classical
  let N := hfin.toFinset.sup id + 1
  have hsub : Function.support f ⊆ ↑(Finset.range (N * B)) := by
    intro q hq
    apply Finset.mem_range.mpr
    have hqN : q < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hq))
    exact hqN.trans_le (Nat.le_mul_of_pos_right N hB)
  have hsub' : Function.support (fun q => if sel (q / B) then f q else 0) ⊆ ↑(Finset.range (N * B)) := by
    intro q hq
    apply hsub
    by_contra hz
    apply hq
    have hf0 : f q = 0 := by simpa only [Function.mem_support, not_not] using hz
    by_cases hs : sel (q / B) <;> simp [hs, hf0]
  rw [finsum_eq_sum_of_support_subset _ hsub, finsum_eq_sum_of_support_subset _ hsub',
    grouped_range, grouped_range]
  apply Finset.sum_congr rfl
  intro p hp
  have hdiv : ∀ r ∈ Finset.range B, (B * p + r) / B = p := by
    intro r hr
    rw [Nat.mul_add_div hB, Nat.div_eq_of_lt (Finset.mem_range.mp hr), add_zero]
  by_cases hs : sel p
  · apply Finset.sum_congr rfl
    intro r hr
    rw [hdiv r hr, if_pos hs]
  · rw [hblock p hs]
    symm
    apply Finset.sum_eq_zero
    intro r hr
    rw [hdiv r hr, if_neg hs]

end Hilbert16.MixedLayers.SmallTerminalLeaf
