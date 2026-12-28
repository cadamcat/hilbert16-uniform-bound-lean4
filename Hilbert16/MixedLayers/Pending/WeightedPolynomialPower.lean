import Hilbert16.MixedLayers.FastAdmissibilityDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators

private theorem weightedExponent_add {d : ℕ} (w : Fin d → ℝ)
    (mu nu : Fin d →₀ ℕ) :
    (∑ i, w i * ((mu + nu) i : ℝ)) =
      (∑ i, w i * (mu i : ℝ)) + (∑ i, w i * (nu i : ℝ)) := by
  simp [Finsupp.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

private theorem polynomial_mul_weight_support {d : ℕ} (w : Fin d → ℝ)
    (delta epsilon : ℝ) (p q : MvPolynomial (Fin d) ℂ)
    (hp : ∀ nu, p.coeff nu ≠ 0 → delta ≤ ∑ i, w i * (nu i : ℝ))
    (hq : ∀ nu, q.coeff nu ≠ 0 → epsilon ≤ ∑ i, w i * (nu i : ℝ))
    (mu : Fin d →₀ ℕ) (hmul : (p * q).coeff mu ≠ 0) :
    delta + epsilon ≤ ∑ i, w i * (mu i : ℝ) := by
  classical
  rw [MvPolynomial.coeff_mul] at hmul
  obtain ⟨x, hx, hterm⟩ :
      ∃ x ∈ Finset.HasAntidiagonal.antidiagonal mu,
        p.coeff x.1 * q.coeff x.2 ≠ 0 := by
    by_contra h
    have hzero : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal mu,
        p.coeff x.1 * q.coeff x.2 = 0 := by
      intro x hx
      apply not_ne_iff.mp
      intro hne
      exact h ⟨x, hx, hne⟩
    exact hmul (Finset.sum_eq_zero hzero)
  have hxsum : x.1 + x.2 = mu :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hleft := hp x.1 (left_ne_zero_of_mul hterm)
  have hright := hq x.2 (right_ne_zero_of_mul hterm)
  calc
    delta + epsilon ≤
        (∑ i, w i * (x.1 i : ℝ)) + (∑ i, w i * (x.2 i : ℝ)) :=
      add_le_add hleft hright
    _ = ∑ i, w i * (mu i : ℝ) := by
      rw [← hxsum, weightedExponent_add]

/-- Weighted lower support bounds add under polynomial powers.
Source: `08-mixed.tex:1014–1022,1368–1374`. -/
theorem polynomial_pow_weight_support {d : ℕ} (w : Fin d → ℝ) (delta : ℝ)
    (f : MvPolynomial (Fin d) ℂ)
    (hf : ∀ nu, f.coeff nu ≠ 0 → delta ≤ ∑ i, w i * (nu i : ℝ)) :
    ∀ (degree : ℕ) (mu : Fin d →₀ ℕ), (f ^ degree).coeff mu ≠ 0 →
      (degree : ℝ) * delta ≤ ∑ i, w i * (mu i : ℝ) := by
  classical
  intro degree
  induction degree with
  | zero =>
      intro mu hcoeff
      have hmu : mu = 0 := by
        by_contra hmu
        have hmu' : (0 : Fin d →₀ ℕ) ≠ mu := fun heq => hmu heq.symm
        have hzero : (f ^ 0).coeff mu = 0 := by
          simp [pow_zero, MvPolynomial.coeff_one, hmu']
        exact hcoeff hzero
      subst mu
      simp
  | succ degree ih =>
      intro mu hcoeff
      rw [pow_succ] at hcoeff
      have hbound := polynomial_mul_weight_support w
        ((degree : ℝ) * delta) delta (f ^ degree) f ih hf mu hcoeff
      calc
        ((degree + 1 : ℕ) : ℝ) * delta = (degree : ℝ) * delta + delta := by
          push_cast
          ring
        _ ≤ ∑ i, w i * (mu i : ℝ) := hbound

end Hilbert16.MixedLayers
