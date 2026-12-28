import Mathlib.Analysis.Complex.Polynomial.Basic
import Hilbert16.ScalarSubdivision.NormalizedComparableDenominator
import Hilbert16.ScalarSubdivision.NormalizedRationalBoundsGoal
import Hilbert16.ScalarSubdivision.RationalCoefficientNormalization
/-! # Bounded inverse-pole factors for every pole-free denominator -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set

theorem inversePolePolynomial_append_zero {l s : ℕ} (u : Fin l → ℂ) :
    inversePolePolynomial (Fin.append u (fun _ : Fin s => 0)) = inversePolePolynomial u := by
  unfold inversePolePolynomial
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, Polynomial.C_0, zero_mul, sub_zero,
    Finset.prod_const_one, mul_one]

theorem exists_padded_inversePolePolynomial {l q : ℕ} (hlq : l ≤ q)
    (u : Fin l → ℂ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ k, ‖u k‖ ≤ B) :
    ∃ v : Fin q → ℂ, inversePolePolynomial v = inversePolePolynomial u ∧ ∀ k, ‖v k‖ ≤ B := by
  have hcard : l + (q - l) = q := Nat.add_sub_of_le hlq
  have h : ∃ v : Fin (l + (q - l)) → ℂ,
      inversePolePolynomial v = inversePolePolynomial u ∧ ∀ k, ‖v k‖ ≤ B := by
    refine ⟨Fin.append u (fun _ => 0), inversePolePolynomial_append_zero u, ?_⟩
    intro k
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k
    · simpa only [Fin.append_left] using hu j
    · simpa only [Fin.append_right, norm_zero] using hB
  exact Eq.mp (congrArg (fun m : ℕ => ∃ v : Fin m → ℂ,
    inversePolePolynomial v = inversePolePolynomial u ∧ ∀ k, ‖v k‖ ≤ B) hcard) h

/-- A denominator without poles in a fixed disk has a normalized
factorization with uniformly bounded inverse poles. Multiplicities are
retained and zero inverse poles pad all smaller degrees to one fixed
tuple size. Source: 09-subdivision.tex:326–340. -/
theorem exists_inversePolePolynomial_of_poleFree (D : Polynomial ℝ) {q : ℕ}
    (hdegree : D.natDegree ≤ q) {r : ℝ} (hr : 0 < r)
    (hregular : ∀ z ∈ Metric.ball (0 : ℂ) r, D.eval₂ Complex.ofRealHom z ≠ 0) :
    ∃ u : Fin q → ℂ,
      (normalizedRationalDenominator D).map Complex.ofRealHom = inversePolePolynomial u ∧
      ∀ k, ‖u k‖ ≤ r⁻¹ := by
  classical
  let Q := D.map Complex.ofRealHom
  let roots := Q.roots.toList
  let pole : Fin roots.length → ℂ := roots.get
  have hQ0 : Q.eval 0 ≠ 0 := by
    simpa only [Q, Polynomial.eval_map] using hregular 0 (Metric.mem_ball_self hr)
  have hQ : Q ≠ 0 := by
    intro hz
    exact hQ0 (by rw [hz, Polynomial.eval_zero])
  have hlen : roots.length ≤ q := by
    dsimp only [roots]
    rw [Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree,
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    exact hdegree
  have hroot (k : Fin roots.length) : Q.eval (pole k) = 0 :=
    (Polynomial.mem_roots hQ).mp (Multiset.mem_toList.mp (List.get_mem roots k))
  have hnorm (k : Fin roots.length) : r ≤ ‖pole k‖ := by
    by_contra! h
    have hreg := hregular (pole k) (by simpa only [Metric.mem_ball, dist_zero_right] using h)
    exact hreg (by simpa only [Q, Polynomial.eval_map] using hroot k)
  have hpole (k : Fin roots.length) : pole k ≠ 0 :=
    norm_pos_iff.mp (hr.trans_le (hnorm k))
  have hprod (z : ℂ) : ∏ k, (z - pole k) = (Q.roots.map (fun w => z - w)).prod := by
    have hlist : List.ofFn (fun k => z - pole k) = roots.map (fun w => z - w) := by
      rw [List.ofFn_comp' roots.get (fun w => z - w), List.ofFn_get]
    rw [← List.prod_ofFn, hlist, ← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have hfactor (z : ℂ) : D.eval₂ Complex.ofRealHom z = Q.leadingCoeff * ∏ k, (z - pole k) := by
    rw [hprod]
    simpa only [Q, Polynomial.eval_map] using (IsAlgClosed.splits Q).eval_eq_prod_roots z
  have hzero : ((D.eval (0 : ℝ) : ℝ) : ℂ) = Q.leadingCoeff * ∏ k, (-pole k) := by
    have h := hfactor 0
    simp only [Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero, zero_sub] at h
    change ((D.eval (0 : ℝ) : ℝ) : ℂ) = _ at h
    exact h
  have hnormalized : (normalizedRationalDenominator D).map Complex.ofRealHom =
      inversePolePolynomial (fun k => (pole k)⁻¹) := by
    apply Polynomial.funext
    intro z
    rw [Polynomial.eval_map, inversePolePolynomial_eval]
    change (Polynomial.C ((D.eval 0)⁻¹) * D).eval₂ Complex.ofRealHom z = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change (((D.eval 0)⁻¹ : ℝ) : ℂ) * D.eval₂ Complex.ofRealHom z = _
    rw [Complex.ofReal_inv, hfactor, hzero,
      normalized_pole_product _ pole (Polynomial.leadingCoeff_ne_zero.mpr hQ) hpole]
    apply Finset.prod_congr rfl
    intro k _
    rw [div_eq_mul_inv, mul_comm z]
  obtain ⟨u, hu, hbound⟩ := exists_padded_inversePolePolynomial hlen
    (fun k => (pole k)⁻¹) (inv_nonneg.mpr hr.le) (fun k => by
      rw [norm_inv]
      exact inv_anti₀ hr (hnorm k))
  exact ⟨u, hnormalized.trans hu.symm, hbound⟩

#print axioms inversePolePolynomial_append_zero
#print axioms exists_padded_inversePolePolynomial
#print axioms exists_inversePolePolynomial_of_poleFree

end Hilbert16.ScalarSubdivision
