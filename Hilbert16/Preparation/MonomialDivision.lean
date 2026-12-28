import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Hilbert16.Preparation.CoordinateDivision
import Hilbert16.Preparation.Statements
/-!
# Analytic division by a coordinate monomial

Repeated division by the last coordinate gives a convergent quotient and
a polynomial remainder whose coefficients are analytic in the other
coordinates.
-/

namespace Hilbert16.Preparation

open Filter
open scoped Topology BigOperators

/-- Division by a coordinate power has an analytic quotient and analytic remainder coefficients. -/
theorem AnalyticAt.exists_monomialDivision {n : ℕ} {f : Space (n + 1) → ℝ}
    (hf : AnalyticAt ℝ f 0) (d : ℕ) :
    ∃ (q : Space (n + 1) → ℝ) (c : Fin d → Space n → ℝ),
      AnalyticAt ℝ q 0 ∧ (∀ j, AnalyticAt ℝ (c j) 0) ∧
      ∀ᶠ z in 𝓝 (0 : Space (n + 1)),
        f z = z (Fin.last n) ^ d * q z +
          ∑ j : Fin d, c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ) := by
  classical
  let J : Space n →L[ℝ] Space (n + 1) :=
    ContinuousLinearMap.pi
      (Fin.snoc (fun j : Fin n => (ContinuousLinearMap.proj j : Space n →L[ℝ] ℝ)) 0)
  let K : Space (n + 1) →L[ℝ] Space n :=
    ContinuousLinearMap.pi (fun j : Fin n => ContinuousLinearMap.proj j.castSucc)
  have hJ (x : Space n) : J x = Fin.snoc x 0 := by
    ext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [J, ContinuousLinearMap.pi_apply]
    · simp [J, ContinuousLinearMap.pi_apply]
  have hK (z : Space (n + 1)) : K z = Fin.init z := rfl
  induction d generalizing f with
  | zero =>
      refine ⟨f, Fin.elim0, hf, (fun j => Fin.elim0 j), ?_⟩
      exact Filter.Eventually.of_forall fun z => by simp
  | succ d ih =>
      let c₀ : Space n → ℝ := fun x => f (J x)
      have hc₀ : AnalyticAt ℝ c₀ 0 :=
        hf.comp_of_eq (J.analyticAt 0) (map_zero J)
      have hbase : AnalyticAt ℝ (fun z => c₀ (K z)) 0 :=
        hc₀.comp_of_eq (K.analyticAt 0) (map_zero K)
      have hvanish : ∀ᶠ z in 𝓝 (0 : Space (n + 1)),
          z (Fin.last n) = 0 → f z - c₀ (K z) = 0 :=
        Filter.Eventually.of_forall fun z hz => by
          have hJK : J (K z) = z := by
            rw [hJ, hK, ← hz]
            exact Fin.snoc_init_self z
          simp only [c₀, hJK, sub_self]
      obtain ⟨q₁, hq₁, hdiv⟩ :=
        AnalyticAt.exists_coordinateDivision (hf.sub hbase) (Fin.last n) hvanish
      obtain ⟨q, c, hq, hc, hrec⟩ := ih hq₁
      refine ⟨q, Fin.cons c₀ c, hq, ?_, ?_⟩
      · intro j
        exact Fin.cases hc₀ (fun k => hc k) j
      · filter_upwards [hdiv, hrec] with z hz hzr
        have hsum :
            (∑ j : Fin (d + 1), (Fin.cons c₀ c : Fin (d + 1) → Space n → ℝ) j (Fin.init z) *
              z (Fin.last n) ^ (j : ℕ)) =
            c₀ (Fin.init z) + z (Fin.last n) *
              ∑ j : Fin d, c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
            pow_zero, mul_one, pow_succ]
          rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
        have hz' : f z = z (Fin.last n) * q₁ z + c₀ (Fin.init z) :=
          (sub_eq_iff_eq_add).mp hz
        rw [hsum, hz', hzr, pow_succ]
        ring

end Hilbert16.Preparation
