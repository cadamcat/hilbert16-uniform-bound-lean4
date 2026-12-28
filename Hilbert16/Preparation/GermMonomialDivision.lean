import Hilbert16.Preparation.GermMaximalIdeal
import Hilbert16.Preparation.GermPullback
import Hilbert16.Preparation.Germs
import Hilbert16.Preparation.MonomialDivision
import Hilbert16.Preparation.Statements
/-!
# Monomial division in the analytic germ ring

Every analytic germ is the sum of a multiple of a coordinate power and a
polynomial of smaller degree in that coordinate, with analytic parameter germs
as coefficients.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology BigOperators

/-- Extend a parameter germ by making it independent of the last coordinate. -/
noncomputable def analyticGermExtendLast (n : ℕ) :
    AnalyticGerm n →+* AnalyticGerm (n + 1) :=
  analyticGermPullback (ContinuousLinearMap.pi
    (fun j : Fin n => ContinuousLinearMap.proj j.castSucc))

/-- Division by a coordinate power gives a finite remainder with parameter-germ coefficients. -/
theorem analyticGerm_monomialDivision (n d : ℕ) (a : AnalyticGerm (n + 1)) :
    ∃ (q : AnalyticGerm (n + 1)) (c : Fin d → AnalyticGerm n),
      a = coordinateGerm (Fin.last n) ^ d * q +
        ∑ j : Fin d, analyticGermExtendLast n (c j) *
          coordinateGerm (Fin.last n) ^ (j : ℕ) := by
  classical
  rcases a with ⟨a, f, hf, rfl⟩
  obtain ⟨q, c, hq, hc, hdiv⟩ := AnalyticAt.exists_monomialDivision hf d
  refine ⟨analyticGermOf q hq, fun j => analyticGermOf (c j) (hc j), ?_⟩
  have hsum :
      (∑ j : Fin d, fun z : Space (n + 1) =>
        c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) =
      (fun z : Space (n + 1) =>
        ∑ j : Fin d, c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) := by
    funext z
    simp only [Finset.sum_apply]
  apply Subtype.ext
  calc
    _ = ((fun z : Space (n + 1) => z (Fin.last n) ^ d * q z +
        ∑ j : Fin d, c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) :
          Germ (𝓝 (0 : Space (n + 1))) ℝ) := Germ.coe_eq.mpr hdiv
    _ = ((fun z : Space (n + 1) => z (Fin.last n) ^ d * q z) :
          Germ (𝓝 (0 : Space (n + 1))) ℝ) +
        ∑ j : Fin d, ((fun z : Space (n + 1) =>
          c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) :
            Germ (𝓝 (0 : Space (n + 1))) ℝ) := by
      change (Germ.coeRingHom (R := ℝ) (𝓝 (0 : Space (n + 1))))
        ((fun z : Space (n + 1) => z (Fin.last n) ^ d * q z) +
          (fun z : Space (n + 1) =>
            ∑ j : Fin d, c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ))) = _
      rw [map_add, ← hsum, map_sum]
      rfl
    _ = _ := by
      change _ = (analyticGermRing (n + 1)).subtype
        (coordinateGerm (Fin.last n) ^ d * analyticGermOf q hq +
          ∑ j : Fin d, analyticGermExtendLast n (analyticGermOf (c j) (hc j)) *
            coordinateGerm (Fin.last n) ^ (j : ℕ))
      rw [map_add, map_mul, map_pow, map_sum]
      congr 1

end Hilbert16.Preparation
