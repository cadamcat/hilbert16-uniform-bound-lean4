import Hilbert16.Preparation.GermDomain
import Hilbert16.Preparation.MonomialDivision
import Hilbert16.Preparation.Statements
/-!
# Uniqueness for analytic monomial division

A monomial quotient and a lower-degree polynomial remainder cannot cancel
as germs unless the quotient and every remainder coefficient vanish.
Restriction to the coordinate hyperplane determines the constant coefficient;
cancellation of the coordinate then gives an induction on the degree.
-/

namespace Hilbert16.Preparation

open Filter Set
open scoped Topology BigOperators

/-- A zero monomial division identity has zero quotient and zero remainder coefficients. -/
theorem monomialDivision_zero_unique {n d : ℕ}
    {q : Space (n + 1) → ℝ} {c : Fin d → Space n → ℝ}
    (hq : AnalyticAt ℝ q 0) (hc : ∀ j, AnalyticAt ℝ (c j) 0)
    (hzero : (fun z : Space (n + 1) => z (Fin.last n) ^ d * q z +
      ∑ j : Fin d, c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ))
      =ᶠ[𝓝 (0 : Space (n + 1))] 0) :
    q =ᶠ[𝓝 (0 : Space (n + 1))] 0 ∧
      ∀ j, c j =ᶠ[𝓝 (0 : Space n)] 0 := by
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
  have hJ_tendsto : Tendsto J (𝓝 (0 : Space n)) (𝓝 0) := by
    simpa only [map_zero] using J.continuous.tendsto (0 : Space n)
  have hK_tendsto : Tendsto K (𝓝 (0 : Space (n + 1))) (𝓝 0) := by
    simpa only [map_zero] using K.continuous.tendsto (0 : Space (n + 1))
  have ht : AnalyticAt ℝ (fun z : Space (n + 1) => z (Fin.last n)) 0 :=
    (ContinuousLinearMap.proj (Fin.last n) : Space (n + 1) →L[ℝ] ℝ).analyticAt 0
  have ht_ne : ¬ (fun z : Space (n + 1) => z (Fin.last n))
      =ᶠ[𝓝 (0 : Space (n + 1))] 0 := by
    intro hz
    have hglobal :=
      (ContinuousLinearMap.proj (Fin.last n) : Space (n + 1) →L[ℝ] ℝ).analyticOnNhd univ
      |>.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ 0) hz
    have he := hglobal (x := (Pi.single (Fin.last n) (1 : ℝ) : Space (n + 1))) (mem_univ _)
    simpa only [ContinuousLinearMap.proj_apply, Pi.single_eq_same, Pi.zero_apply,
      one_ne_zero] using he
  induction d with
  | zero =>
      exact ⟨by simpa using hzero, fun j => Fin.elim0 j⟩
  | succ d ih =>
      have hhead : c 0 =ᶠ[𝓝 (0 : Space n)] 0 := by
        filter_upwards [hzero.comp_tendsto hJ_tendsto] with x hx
        simpa [hJ, Fin.sum_univ_succ, pow_succ] using hx
      have hheadK : (fun z => c 0 (K z)) =ᶠ[𝓝 (0 : Space (n + 1))] 0 :=
        hhead.comp_tendsto hK_tendsto
      let R : Space (n + 1) → ℝ := fun z => z (Fin.last n) ^ d * q z +
        ∑ j : Fin d, c j.succ (Fin.init z) * z (Fin.last n) ^ (j : ℕ)
      have hR : AnalyticAt ℝ R 0 :=
        ((ht.pow d).mul hq).add (Finset.univ.analyticAt_fun_sum fun j _ =>
          ((hc j.succ).comp_of_eq (K.analyticAt 0) (map_zero K)).mul (ht.pow (j : ℕ)))
      have hproduct : (fun z : Space (n + 1) => z (Fin.last n)) * R
          =ᶠ[𝓝 (0 : Space (n + 1))] 0 := by
        filter_upwards [hzero, hheadK] with z hz hc₀
        change c 0 (Fin.init z) = 0 at hc₀
        have hsum :
            (∑ j : Fin (d + 1), c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) =
            c 0 (Fin.init z) + z (Fin.last n) *
              ∑ j : Fin d, c j.succ (Fin.init z) * z (Fin.last n) ^ (j : ℕ) := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ]
          rw [Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          ring
        calc
          z (Fin.last n) * R z = z (Fin.last n) ^ (d + 1) * q z +
              ∑ j : Fin (d + 1), c j (Fin.init z) * z (Fin.last n) ^ (j : ℕ) := by
            dsimp only [R]
            rw [hsum, hc₀, pow_succ]
            ring
          _ = 0 := hz
      have hRzero : R =ᶠ[𝓝 (0 : Space (n + 1))] 0 :=
        (analyticAt_mul_eq_zero_germ ht hR hproduct).resolve_left ht_ne
      obtain ⟨hqzero, hczero⟩ := ih (fun j => hc j.succ) hRzero
      exact ⟨hqzero, fun j => Fin.cases hhead (fun k => hczero k) j⟩

/-- The analytic quotient and parameter coefficients of monomial division are unique as germs. -/
theorem monomialDivision_unique {n d : ℕ}
    {q₁ q₂ : Space (n + 1) → ℝ} {c₁ c₂ : Fin d → Space n → ℝ}
    (hq₁ : AnalyticAt ℝ q₁ 0) (hq₂ : AnalyticAt ℝ q₂ 0)
    (hc₁ : ∀ j, AnalyticAt ℝ (c₁ j) 0) (hc₂ : ∀ j, AnalyticAt ℝ (c₂ j) 0)
    (heq : (fun z : Space (n + 1) => z (Fin.last n) ^ d * q₁ z +
      ∑ j : Fin d, c₁ j (Fin.init z) * z (Fin.last n) ^ (j : ℕ))
      =ᶠ[𝓝 (0 : Space (n + 1))]
      (fun z : Space (n + 1) => z (Fin.last n) ^ d * q₂ z +
        ∑ j : Fin d, c₂ j (Fin.init z) * z (Fin.last n) ^ (j : ℕ))) :
    q₁ =ᶠ[𝓝 (0 : Space (n + 1))] q₂ ∧
      ∀ j, c₁ j =ᶠ[𝓝 (0 : Space n)] c₂ j := by
  have hdiff : (fun z : Space (n + 1) => z (Fin.last n) ^ d * (q₁ z - q₂ z) +
      ∑ j : Fin d, (c₁ j (Fin.init z) - c₂ j (Fin.init z)) *
        z (Fin.last n) ^ (j : ℕ)) =ᶠ[𝓝 (0 : Space (n + 1))] 0 := by
    filter_upwards [heq] with z hz
    calc
      z (Fin.last n) ^ d * (q₁ z - q₂ z) +
          ∑ j : Fin d, (c₁ j (Fin.init z) - c₂ j (Fin.init z)) *
            z (Fin.last n) ^ (j : ℕ) =
          (z (Fin.last n) ^ d * q₁ z +
            ∑ j : Fin d, c₁ j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) -
          (z (Fin.last n) ^ d * q₂ z +
            ∑ j : Fin d, c₂ j (Fin.init z) * z (Fin.last n) ^ (j : ℕ)) := by
        simp_rw [sub_mul]
        rw [Finset.sum_sub_distrib, mul_sub]
        ring
      _ = 0 := sub_eq_zero.mpr hz
  obtain ⟨hqzero, hczero⟩ := monomialDivision_zero_unique (hq₁.sub hq₂)
    (fun j => (hc₁ j).sub (hc₂ j)) hdiff
  constructor
  · filter_upwards [hqzero] with z hz
    exact sub_eq_zero.mp hz
  · intro j
    filter_upwards [hczero j] with x hx
    exact sub_eq_zero.mp hx

end Hilbert16.Preparation
