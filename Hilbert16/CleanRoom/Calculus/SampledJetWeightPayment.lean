import Hilbert16.CleanRoom.Calculus.WeightedCurveJets
/-! # Absorbing the factors in the sampled mixed jets -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set
open scoped BigOperators

/-- A time-marked word either uses an ordinary source factor with a small sampled
jet, or has an earliest free factor whose old derivative estimate absorbs all the
free path weights in the word. The fixed budget pays the number of factors.
Source: `04-calculus.tex:588–605,856–869,943–967`. -/
theorem sampledJetWeight_payment {N k a d : ℕ} (word : Fin a → Fin N) (order : a ≤ d)
    (ordinarySource : Set (Fin N)) (free : Fin k ↪ Fin N)
    (marked : ∃ e, word e ∈ ordinarySource ∪ range free)
    (weight : Fin N → ℝ) (rate : Fin k → ℝ) (rateOrder : Antitone rate)
    (positiveRates : ∀ l, 0 ≤ rate l) {M W η C bound : ℝ}
    (one : 1 ≤ M) (hW : 0 ≤ W) (hη : 0 ≤ η) (hbound : 0 ≤ bound)
    (nonnegative : ∀ j, 0 ≤ weight j)
    (ordinary : ∀ j, j ∉ range free → weight j ≤ M)
    (smallOrdinary : ∀ j ∈ ordinarySource, weight j ≤ η)
    (freeGrowth : ∀ l, weight (free l) ≤ Real.exp (W * rate l))
    (ordinaryDerivative : (∀ j, word j ∉ range free) → bound ≤ C)
    (freeDerivative : ∀ l, (∃ j, word j = free l) →
      (∀ r j, word j = free r → l ≤ r) →
      Real.exp ((d : ℝ) * (W * rate l)) * bound ≤ η) :
    (∏ j, weight (word j)) * bound ≤ M ^ d * max C 1 * η := by
  classical
  let used := (Finset.univ : Finset (Fin k)).filter (fun l => ∃ j, word j = free l)
  have hM : 0 ≤ M := zero_le_one.trans one
  rcases used.eq_empty_or_nonempty with empty | present
  · have allOrdinary (j : Fin a) : word j ∉ range free := by
      rintro ⟨l, hl⟩
      have member : l ∈ used := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hl.symm⟩⟩
      simp [empty] at member
    obtain ⟨e, small⟩ := marked
    have ordinaryMark : word e ∈ ordinarySource := (show word e ∈ ordinarySource ∨ word e ∈ range free from small).resolve_right (allOrdinary e)
    let rest := (Finset.univ : Finset (Fin a)).erase e
    have restBound : ∏ j ∈ rest, weight (word j) ≤ M ^ d := by
      calc
        _ ≤ ∏ _j ∈ rest, M := Finset.prod_le_prod₀ (fun j _ => nonnegative (word j))
          (fun j _ => ordinary _ (allOrdinary j))
        _ = M ^ rest.card := by simp
        _ ≤ _ := pow_le_pow_right₀ one ((Finset.card_le_univ rest).trans (by simpa using order))
    rw [← Finset.mul_prod_erase Finset.univ (fun j => weight (word j)) (Finset.mem_univ e)]
    change (weight (word e) * ∏ j ∈ rest, weight (word j)) * bound ≤ _
    calc
      _ ≤ (η * M ^ d) * max C 1 := mul_le_mul
        (mul_le_mul (smallOrdinary _ ordinaryMark) restBound
          (Finset.prod_nonneg fun j _ => nonnegative (word j)) hη)
        ((ordinaryDerivative allOrdinary).trans (le_max_left _ _)) hbound (mul_nonneg hη (pow_nonneg hM _))
      _ = _ := by ring
  · let l := used.min' present
    have member : l ∈ used := Finset.min'_mem _ _
    have atWord : ∃ j, word j = free l := (Finset.mem_filter.mp member).2
    have earliest (r : Fin k) (j : Fin a) (hit : word j = free r) : l ≤ r :=
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hit⟩⟩)
    let B := M * Real.exp (W * rate l)
    have expOne : 1 ≤ Real.exp (W * rate l) := Real.one_le_exp (mul_nonneg hW (positiveRates l))
    have oneB : 1 ≤ B := one.trans (le_mul_of_one_le_right hM expOne)
    have each (j : Fin a) : weight (word j) ≤ B := by
      by_cases usesFree : word j ∈ range free
      · obtain ⟨r, hr⟩ := usesFree
        have ordered := rateOrder (earliest r j hr.symm)
        rw [← hr]
        calc
          _ ≤ Real.exp (W * rate r) := freeGrowth r
          _ ≤ Real.exp (W * rate l) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ordered hW)
          _ ≤ _ := le_mul_of_one_le_left (Real.exp_nonneg _) one
      · exact (ordinary _ usesFree).trans (le_mul_of_one_le_right hM expOne)
    have product : (∏ j, weight (word j)) ≤ M ^ d * Real.exp ((d : ℝ) * (W * rate l)) := by
      calc
        _ ≤ ∏ _j : Fin a, B := Finset.prod_le_prod₀ (fun j _ => nonnegative (word j)) (fun j _ => each j)
        _ = B ^ a := by simp
        _ ≤ B ^ d := pow_le_pow_right₀ oneB order
        _ = _ := by rw [show B = M * Real.exp (W * rate l) from rfl, mul_pow, ← Real.exp_nat_mul]
    calc
      _ ≤ (M ^ d * Real.exp ((d : ℝ) * (W * rate l))) * bound :=
        mul_le_mul_of_nonneg_right product hbound
      _ = M ^ d * (Real.exp ((d : ℝ) * (W * rate l)) * bound) := by rw [mul_assoc]
      _ ≤ M ^ d * η := mul_le_mul_of_nonneg_left (freeDerivative l atWord earliest) (by positivity)
      _ ≤ (M ^ d * max C 1) * η := mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (pow_nonneg hM _) (le_max_right _ _)) hη

#print axioms sampledJetWeight_payment

end Hilbert16.CleanRoom
