import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.PrimitiveModels
/-!
# A polynomial in the last variable with series coefficients as a series in all variables
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The monomial of a point appended with a last coordinate factors as the monomial of the initial
coordinates times the last coordinate raised to the appended exponent. -/
private theorem fastMonomial_snoc_last {n : ℕ} (Z : ComplexSpace (n + 1)) (μ : Fin n → ℕ) (m : ℕ) :
    fastMonomial Z (Fin.snoc μ m : Fin (n + 1) → ℕ) =
      fastMonomial (fun i => Z (Fin.castSucc i)) μ * Z (Fin.last n) ^ m := by
  unfold fastMonomial
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- The terms of the joint series whose last exponent equals `m`: a series in the other exponents
times a constant, transported along the injection `μ ↦ Fin.snoc μ m`. -/
private theorem hasSum_snoc_fiber {n : ℕ} (e : (Fin n → ℕ) → ℂ) (m : ℕ) (Z : ComplexSpace (n + 1))
    (he : Summable (fun μ => e μ * fastMonomial (fun i => Z (Fin.castSucc i)) μ)) :
    HasSum (fun α : Fin (n + 1) → ℕ =>
        if α (Fin.last n) = m then e (fun i => α (Fin.castSucc i)) * fastMonomial Z α else 0)
      ((∑' μ, e μ * fastMonomial (fun i => Z (Fin.castSucc i)) μ) * Z (Fin.last n) ^ m) := by
  have hinj : Function.Injective (fun μ : Fin n → ℕ => (Fin.snoc μ m : Fin (n + 1) → ℕ)) := by
    intro μ ν h
    funext i
    have h' := congrFun h (Fin.castSucc i)
    simpa using h'
  have hzero : ∀ α : Fin (n + 1) → ℕ,
      α ∉ Set.range (fun μ : Fin n → ℕ => (Fin.snoc μ m : Fin (n + 1) → ℕ)) →
        (if α (Fin.last n) = m then e (fun i => α (Fin.castSucc i)) * fastMonomial Z α else 0) = 0 := by
    intro α hα
    have hne : α (Fin.last n) ≠ m := by
      intro h
      apply hα
      refine ⟨Fin.init α, ?_⟩
      show (Fin.snoc (Fin.init α) m : Fin (n + 1) → ℕ) = α
      rw [← h]
      simp
    exact if_neg hne
  have hval : ∀ μ : Fin n → ℕ,
      (if (Fin.snoc μ m : Fin (n + 1) → ℕ) (Fin.last n) = m then
        e (fun i => (Fin.snoc μ m : Fin (n + 1) → ℕ) (Fin.castSucc i)) * fastMonomial Z (Fin.snoc μ m)
      else 0) = e μ * fastMonomial (fun i => Z (Fin.castSucc i)) μ * Z (Fin.last n) ^ m := by
    intro μ
    have hl : (Fin.snoc μ m : Fin (n + 1) → ℕ) (Fin.last n) = m := by simp
    have hc : (fun i : Fin n => (Fin.snoc μ m : Fin (n + 1) → ℕ) (Fin.castSucc i)) = μ := by
      funext i
      simp
    rw [if_pos hl, hc, fastMonomial_snoc_last, mul_assoc]
  have hsum : HasSum (fun μ : Fin n → ℕ =>
      e μ * fastMonomial (fun i => Z (Fin.castSucc i)) μ * Z (Fin.last n) ^ m)
      ((∑' μ, e μ * fastMonomial (fun i => Z (Fin.castSucc i)) μ) * Z (Fin.last n) ^ m) :=
    he.hasSum.mul_right _
  refine (hinj.hasSum_iff hzero).mp ?_
  convert hsum using 1
  funext μ
  exact hval μ

/- Proof sketch. Use the equivalence `(Fin n → ℕ) × ℕ ≃ (Fin (n + 1) → ℕ)`, `(μ, m) ↦ Fin.snoc μ m` (inverse `α ↦ (init α,
α (last))`, `Fin.snoc_init_self`), under which `fastMonomial Z (Fin.snoc μ m) = fastMonomial (init Z) μ * Z (last) ^ m`
(`Fin.prod_univ_castSucc`). The summand vanishes for `m > M`, so by `HasSum` over a product supported on finitely many second
coordinates (`hasSum_sum_of_ne_finset_zero` on the `m`-sum of the `HasSum`s in `μ`, combined with `HasSum.prod_fiberwise`, or
`Equiv.hasSum_iff` and `HasSum.sigma`-type lemmas for the finitely many nonzero fibers), the total is
`∑_{m ≤ M} (∑' μ, d m μ (init Z)^μ) Z(last)^m`; each fiber sum is the `HasSum` of `hd` times the constant `Z (last) ^ m`. -/
/-- A polynomial of degree at most `M` in the last variable whose coefficients are summable series in the other variables is
the sum of the corresponding series in all variables. -/
theorem hasSum_fiberSeries {n : ℕ} (d : ℕ → (Fin n → ℕ) → ℂ) (M : ℕ) (Z : ComplexSpace (n + 1))
    (hd : ∀ m ≤ M, Summable (fun μ => d m μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ)) :
    HasSum (fun α : Fin (n + 1) → ℕ => (if α (Fin.last n) ≤ M then d (α (Fin.last n)) (fun i => α (Fin.castAdd 1 i))
        else 0) * fastMonomial Z α)
      (∑ m ∈ Finset.range (M + 1),
        (∑' μ, d m μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) * Z (Fin.last n) ^ m) := by
  -- each fiber of the last coordinate is a constant multiple of a series in the other coordinates
  have key : ∀ m ∈ Finset.range (M + 1), HasSum (fun α : Fin (n + 1) → ℕ =>
      if α (Fin.last n) = m then d m (fun i => α (Fin.castAdd 1 i)) * fastMonomial Z α else 0)
      ((∑' μ, d m μ * fastMonomial (fun i => Z (Fin.castAdd 1 i)) μ) * Z (Fin.last n) ^ m) := by
    intro m hm
    exact hasSum_snoc_fiber (d m) m Z (hd m (by have := Finset.mem_range.mp hm; omega))
  -- the summand is the finite sum of the fiber indicators over `m ≤ M`
  have hpt : ∀ α : Fin (n + 1) → ℕ,
      (if α (Fin.last n) ≤ M then d (α (Fin.last n)) (fun i => α (Fin.castAdd 1 i)) else 0) * fastMonomial Z α
        = ∑ m ∈ Finset.range (M + 1),
          (if α (Fin.last n) = m then d m (fun i => α (Fin.castAdd 1 i)) * fastMonomial Z α else 0) := by
    intro α
    by_cases hk : α (Fin.last n) ≤ M
    · have hmem : α (Fin.last n) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
      rw [if_pos hk, Finset.sum_ite_eq, if_pos hmem]
    · rw [if_neg hk, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro m hm
      have hne : α (Fin.last n) ≠ m := by
        intro h
        have := Finset.mem_range.mp hm
        omega
      exact if_neg hne
  have hfun : (fun α : Fin (n + 1) → ℕ =>
      (if α (Fin.last n) ≤ M then d (α (Fin.last n)) (fun i => α (Fin.castAdd 1 i)) else 0) * fastMonomial Z α)
      = fun α => ∑ m ∈ Finset.range (M + 1),
          (if α (Fin.last n) = m then d m (fun i => α (Fin.castAdd 1 i)) * fastMonomial Z α else 0) :=
    funext hpt
  rw [hfun]
  exact hasSum_sum key

end Hilbert16.MixedLayers
