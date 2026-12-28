import Hilbert16.Preparation.GermMaximalIdeal
import Hilbert16.Preparation.GermMonomialDivision
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.MonomialUniqueness
import Hilbert16.Preparation.Statements
/-!
# Uniqueness of monomial division in the analytic germ ring

A multiple of a coordinate power cannot cancel a lower-degree polynomial
with analytic parameter germs as coefficients unless the quotient and all
the coefficients vanish.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology BigOperators

/-- A zero monomial division identity has zero quotient and zero parameter germs. -/
theorem analyticGerm_monomialDivision_zero_unique {n d : ℕ}
    {q : AnalyticGerm (n + 1)} {c : Fin d → AnalyticGerm n}
    (hzero : coordinateGerm (Fin.last n) ^ d * q +
      ∑ j : Fin d, analyticGermExtendLast n (c j) *
        coordinateGerm (Fin.last n) ^ (j : ℕ) = 0) :
    q = 0 ∧ ∀ j, c j = 0 := by
  classical
  rcases q with ⟨q, f, hf, rfl⟩
  choose g hg hgeq using fun j => (c j).property
  have hc (j : Fin d) : c j = analyticGermOf (g j) (hg j) :=
    Subtype.ext (hgeq j).symm
  have hsum :
      (∑ j : Fin d, fun z : Space (n + 1) =>
        g j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) =
      (fun z : Space (n + 1) =>
        ∑ j : Fin d, g j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) := by
    funext z
    simp only [Finset.sum_apply]
  have hzero' : ((fun z : Space (n + 1) => z (Fin.last n) ^ d * f z +
      ∑ j : Fin d, g j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) :
        Germ (𝓝 (0 : Space (n + 1))) ℝ) = 0 := by
    calc
      _ = ((fun z : Space (n + 1) => z (Fin.last n) ^ d * f z) :
            Germ (𝓝 (0 : Space (n + 1))) ℝ) +
          ∑ j : Fin d, ((fun z : Space (n + 1) =>
            g j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) :
              Germ (𝓝 (0 : Space (n + 1))) ℝ) := by
        change (Germ.coeRingHom (R := ℝ) (𝓝 (0 : Space (n + 1))))
          ((fun z : Space (n + 1) => z (Fin.last n) ^ d * f z) +
            (fun z : Space (n + 1) =>
              ∑ j : Fin d, g j (Fin.init z) * z (Fin.last n) ^ (j : ℕ))) = _
        rw [map_add, ← hsum, map_sum]
        rfl
      _ = 0 := by
        have hval := congrArg (analyticGermRing (n + 1)).subtype hzero
        simp_rw [hc] at hval
        rw [map_add, map_mul, map_pow, map_sum, map_zero] at hval
        exact hval
  obtain ⟨hqzero, hczero⟩ := monomialDivision_zero_unique hf hg (Germ.coe_eq.mp hzero')
  constructor
  · apply Subtype.ext
    exact Germ.coe_eq.mpr hqzero
  · intro j
    rw [hc j]
    apply Subtype.ext
    exact Germ.coe_eq.mpr (hczero j)

/-- The quotient and parameter-germ remainder in monomial division are unique. -/
theorem analyticGerm_monomialDivision_unique {n d : ℕ}
    {q₁ q₂ : AnalyticGerm (n + 1)} {c₁ c₂ : Fin d → AnalyticGerm n}
    (heq : coordinateGerm (Fin.last n) ^ d * q₁ +
      ∑ j : Fin d, analyticGermExtendLast n (c₁ j) *
        coordinateGerm (Fin.last n) ^ (j : ℕ) =
      coordinateGerm (Fin.last n) ^ d * q₂ +
        ∑ j : Fin d, analyticGermExtendLast n (c₂ j) *
          coordinateGerm (Fin.last n) ^ (j : ℕ)) :
    q₁ = q₂ ∧ c₁ = c₂ := by
  have hdiff : coordinateGerm (Fin.last n) ^ d * (q₁ - q₂) +
      ∑ j : Fin d, analyticGermExtendLast n (c₁ j - c₂ j) *
        coordinateGerm (Fin.last n) ^ (j : ℕ) = 0 := by
    calc
      _ = (coordinateGerm (Fin.last n) ^ d * q₁ +
          ∑ j : Fin d, analyticGermExtendLast n (c₁ j) *
            coordinateGerm (Fin.last n) ^ (j : ℕ)) -
        (coordinateGerm (Fin.last n) ^ d * q₂ +
          ∑ j : Fin d, analyticGermExtendLast n (c₂ j) *
            coordinateGerm (Fin.last n) ^ (j : ℕ)) := by
        simp_rw [map_sub, sub_mul]
        rw [Finset.sum_sub_distrib, mul_sub]
        ring
      _ = 0 := sub_eq_zero.mpr heq
  obtain ⟨hq, hc⟩ := analyticGerm_monomialDivision_zero_unique hdiff
  exact ⟨sub_eq_zero.mp hq, funext fun j => sub_eq_zero.mp (hc j)⟩

end Hilbert16.Preparation
