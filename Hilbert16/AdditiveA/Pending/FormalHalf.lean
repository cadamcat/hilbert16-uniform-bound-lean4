import Hilbert16.AdditivePrimitives.FormalSlow
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.PrimitiveModels
/-! # Canonical formal slow primitives on the half boxes -/

noncomputable section

namespace Hilbert16.AdditiveA

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Repeat the record built in
`Hilbert16.Blueprint.Packages.additive_formal_slow_primitives_proof`
(`Hilbert16/AdditivePrimitives/FormalSlow.lean:683`) verbatim: profile radius
`A.profileRadius / 2`, parameter radius `A.parameterRadius / 2`, polynomial
`Hilbert16.AdditivePrimitives.formalPolynomial A`, constant
`∑ d ∈ Finset.range (length + 1), gevreyConst A d`, and the same field proofs
(`analyticOnNhd_formalCoef`, `formalPolynomial_natDegree`, `formal_equation`,
`formal_canonical`, `formalCoef_bound`). Both radius equalities are `rfl`. -/
/-- The canonical formal slow primitives exist on the half boxes of the
series, so their rooms are a fixed fraction of the coefficient rooms.
Source: `06-additive.tex:743–765,791–811`. -/
theorem exists_formalSlowPrimitives_half {S : SlowProfileList} {p length : ℕ}
    (A : AdditiveSlowSeries S p length) :
    ∃ B : FormalSlowPrimitives A, B.profileRadius = A.profileRadius / 2 ∧
      B.parameterRadius = A.parameterRadius / 2 := by
  have hK : 0 < ∑ d ∈ Finset.range (length + 1), AdditivePrimitives.gevreyConst A d := by
    refine lt_of_lt_of_le zero_lt_one ?_
    calc (1 : ℝ) ≤ AdditivePrimitives.gevreyConst A 0 := AdditivePrimitives.one_le_gevreyConst A 0
      _ ≤ _ := Finset.single_le_sum (f := AdditivePrimitives.gevreyConst A)
          (fun d _ => zero_le_one.trans (AdditivePrimitives.one_le_gevreyConst A d)) (by simp)
  refine ⟨{ profileRadius := A.profileRadius / 2
            profileRadius_positive := half_pos A.profileRadius_positive
            profileRadius_smaller := half_lt_self A.profileRadius_positive
            parameterRadius := A.parameterRadius / 2
            parameterRadius_positive := half_pos A.parameterRadius_positive
            parameterRadius_smaller := half_lt_self A.parameterRadius_positive
            polynomial := AdditivePrimitives.formalPolynomial A
            analytic := ?_
            empty_word := ?_
            log_degree := ?_
            equation := ?_
            canonical := ?_
            constant := ∑ d ∈ Finset.range (length + 1), AdditivePrimitives.gevreyConst A d
            constant_positive := hK
            gevrey := ?_ }, rfl, rfl⟩
  · intro i k j l hik _
    have h : (fun x => (AdditivePrimitives.formalPolynomial A i k j x).coeff l) = AdditivePrimitives.formalCoef A (k - i) k j l := by
      funext x; exact AdditivePrimitives.formalPolynomial_coeff A hik j x l
    rw [h]; exact AdditivePrimitives.analyticOnNhd_formalCoef A _ _ _ _
  · intro i j x _
    simp only [AdditivePrimitives.formalPolynomial, le_refl, ite_true, Nat.sub_self, zero_add, Finset.range_one,
      Finset.sum_singleton, AdditivePrimitives.formalCoef]
    split_ifs <;> simp_all
  · intro i k j x _ _ _ _
    exact AdditivePrimitives.formalPolynomial_natDegree A i k j x
  · intro e k j l x hek hk hx1 hx2
    exact AdditivePrimitives.formal_equation A e hek hk j l ⟨hx1, hx2⟩
  · intro e k j μ η hek hk hη
    exact AdditivePrimitives.formal_canonical A e hek hk j μ η hη
  · intro i k j x hik hk hx1 hx2
    have h := AdditivePrimitives.formalCoef_bound A (k - i) k j (by omega) hk x ⟨hx1, hx2⟩
    simp_rw [AdditivePrimitives.formalPolynomial_coeff A hik]
    refine h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans (AdditivePrimitives.one_le_gevreyConst A _)) ?_ _) (Nat.cast_nonneg _))
    exact Finset.single_le_sum (f := AdditivePrimitives.gevreyConst A)
      (fun d _ => zero_le_one.trans (AdditivePrimitives.one_le_gevreyConst A d)) (Finset.mem_range.mpr (by omega))

end Hilbert16.AdditiveA
