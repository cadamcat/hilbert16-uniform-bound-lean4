import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedExceptionalModulus
import Hilbert16.CleanRoom.Calculus.PreparedExceptionalUniformModulus
/-! # Exceptional bounds from the actual marked incoming rate -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k}

/-- An exponential bound for the unmarked part of the incoming rate
pays every finite loss in the angular exceptional estimate, uniformly
on a ray recorded by the last logarithm. Source: `02-flags.tex:793–835`. -/
theorem nativeExceptionalEstimates_of_markedRates (F : FlagSignature m k) {A₀ p anchorFloor : ℝ}
    (A₀Nonnegative : 0 ≤ A₀) (pNonnegative : 0 ≤ p) (anchorNonnegative : 0 ≤ anchorFloor) :
    ∃ (K : ℝ) (error : ℕ → VanishingModulus), 2 ≤ K ∧
      ∀ (P : FreePath F) (t : ℝ) (j : Fin m) (pos : 0 < j.val),
        -anchorFloor ≤ P.anchor → 1 ≤ P.referenceLog j t →
        Real.exp t ≤ P.referenceLog j t →
        0 ≤ P.rate ⟨j.val - 1, by omega⟩ t →
        let i : Fin m := ⟨j.val - 1, by omega⟩
        (let offset := (P.uncappedAnchor i).getD 0 * Real.exp (t - P.anchor)
         offset ≤ P.rate i t ∧ P.rate i t ≤ A₀ * Real.exp (p * P.referenceLog j t) + offset) →
        (∀ N : ℕ, Real.log (2 + P.rate i t) ≤ K * P.enteringExceptional j +
            (error N).value t * P.scale j t / (1 + P.referenceLog j t) ^ N) ∧
        (K < P.enteringExceptional j →
          Real.exp (P.enteringExceptional j) * Real.exp (t - P.anchor) / K ≤ P.rate i t) := by
  let K := max 2 (1 + p + anchorFloor + Real.log (1 + A₀))
  have KLarge : 2 ≤ K := le_max_left _ _
  obtain ⟨error, paid⟩ := preparedExceptional_allPowers (zero_le_two.trans KLarge)
  refine ⟨K, error, KLarge, ?_⟩
  intro P t j jPositive anchor nextOne clock ratePositive i gap
  have nextNonnegative := zero_le_one.trans nextOne
  have exceptional : P.enteringExceptional j = P.exceptional i := by
    rw [FreePath.enteringExceptional, dif_pos jPositive]
  let x := (P.uncappedAnchor i).getD 0
  have xNonnegative : 0 ≤ x := by
    cases mark : P.uncappedAnchor i with
    | none => simp [x, mark]
    | some offset => simpa [x, mark] using (P.uncapped_positive i offset mark).le
  have atMark : Real.log (2 + x) ≤ P.exceptional i := by
    cases mark : P.uncappedAnchor i with
    | none =>
      have logTwo : Real.log 2 ≤ 1 := by
        linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      simpa [x, FreePath.exceptional, mark] using logTwo
    | some offset => simp [x, FreePath.exceptional, mark]
  have Dnonnegative : 0 ≤ P.exceptional i := (Real.log_nonneg (by linarith only [xNonnegative])).trans atMark
  have main := log_rate_le_exceptional_add_log anchor anchorNonnegative nextOne clock
    ratePositive xNonnegative atMark A₀Nonnegative pNonnegative gap.2
  refine ⟨?_, ?_⟩
  · intro N
    rw [exceptional]
    have markPaid : P.exceptional i ≤ K * P.exceptional i := by
      have Kone : 1 ≤ K := (by norm_num : (1 : ℝ) ≤ 2).trans KLarge
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right Kone Dnonnegative)
    have growth := mul_le_mul_of_nonneg_right
      (le_max_right 2 (1 + p + anchorFloor + Real.log (1 + A₀))) nextNonnegative
    exact main.trans (add_le_add markPaid (growth.trans (paid N t (P.referenceLog j t) nextOne clock)))
  · intro huge
    rw [exceptional] at huge ⊢
    cases mark : P.uncappedAnchor i with
    | none =>
      rw [FreePath.exceptional, mark] at huge
      exfalso
      linarith only [huge, KLarge]
    | some offset =>
      have offsetSpeed : offset * Real.exp (t - P.anchor) ≤ P.rate i t := by
        simpa [mark] using gap.1
      rw [FreePath.exceptional, mark] at huge ⊢
      exact exceptional_offset_speed_lower (P.uncapped_positive i offset mark).le KLarge huge offsetSpeed

#print axioms nativeExceptionalEstimates_of_markedRates

end Hilbert16.CleanRoom
