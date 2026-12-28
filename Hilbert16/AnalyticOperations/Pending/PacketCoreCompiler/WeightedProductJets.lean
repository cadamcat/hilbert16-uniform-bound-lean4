import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.FiniteProductJetBounds
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Differentiated finite products retaining their total owning exponent -/

noncomputable section

namespace Hilbert16.AnalyticOperations.ArgumentTaylor

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open scoped BigOperators

/-- Each differentiated factor spends its own fixed loss. The product
retains the sum of all original exponents, including repeated factors. -/
theorem norm_independentJet_finprod_exponential {d : ℕ} {ι : Type*}
    (I : Finset ι) (F : ι → ComplexSpace d → ℂ) (a : ι → ℝ)
    {U : Set (ComplexSpace d)} (hU : IsOpen U)
    (hF : ∀ i ∈ I, ContDiffOn ℝ (⊤ : ℕ∞) (F i) U)
    {x : ComplexSpace d} (hx : x ∈ U) {r : ℕ} {M η S : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ i ∈ I, ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (F i) x‖ ≤ M * Real.exp (-(a i - η) * S)) :
    ∀ w : List (ComplexDerivativeSlot d), w.length ≤ r →
      ‖complexIndependentJet w (fun y => ∏ i ∈ I, F i y) x‖ ≤
        ((2 : ℝ) ^ r * M) ^ I.card *
          Real.exp (-((∑ i ∈ I, a i) - (I.card : ℝ) * η) * S) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro w _
    by_cases hw : w = []
    · subst w; simp [complexIndependentJet]
    · simpa only [Finset.prod_empty, Finset.card_empty, Finset.sum_empty,
        Nat.cast_zero, zero_mul, sub_self, neg_zero, Real.exp_zero, pow_zero,
        mul_one, complexIndependentJet_const w 1 x hw, norm_zero] using
        (zero_le_one : (0 : ℝ) ≤ 1)
  | @insert i I hi ih =>
    intro w hw
    have hFI := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hBI := fun j hj => hbound j (Finset.mem_insert_of_mem hj)
    have hprod := ih hFI hBI
    have hm := norm_independentJet_mul_uniform hU (hF i (Finset.mem_insert_self _ _))
      (contDiffOn_prod hFI) (mul_nonneg hM (Real.exp_nonneg _))
      (by positivity : 0 ≤ ((2 : ℝ) ^ r * M) ^ I.card *
        Real.exp (-((∑ j ∈ I, a j) - (I.card : ℝ) * η) * S)) hx
      (hbound i (Finset.mem_insert_self _ _)) hprod w hw
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Finset.sum_insert hi, Nat.cast_add, Nat.cast_one]
    apply hm.trans_eq
    rw [pow_succ,
      show -(a i + (∑ j ∈ I, a j) - ((I.card : ℝ) + 1) * η) * S =
        -(a i - η) * S + -((∑ j ∈ I, a j) - (I.card : ℝ) * η) * S by ring,
      Real.exp_add]
    ring

end Hilbert16.AnalyticOperations.ArgumentTaylor
