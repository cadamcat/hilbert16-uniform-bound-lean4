import Hilbert16.AdditiveB.MajorantDefs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The drift products are bounded by the scaled drift majorant -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The coefficient of the truncated total-degree monomial sum of a coefficient array
below the cutoff is the array entry itself: the `Fin (N + 1)` index type and the
degree filter select each multi-index of total degree at most `N` exactly once. -/
private theorem coeff_truncated_monomial_sum {n : ℕ} {R : Type*} [CommSemiring R] {N : ℕ}
    (c : (Fin n → ℕ) → R) (m : Fin n →₀ ℕ) (hdeg : (∑ i, m i) ≤ N) :
    (∑ μs ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
        (fun μs => (∑ i, (μs i).val) ≤ N),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun i => (μs i).val))
        (c (fun i => (μs i).val))).coeff m = c fun i => m i := by
  classical
  have hcoord (i : Fin n) : m i ≤ N := by
    calc m i ≤ ∑ j : Fin n, m j :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
      _ ≤ N := hdeg
  let μm : Fin n → Fin (N + 1) := fun i => ⟨m i, Nat.lt_succ_of_le (hcoord i)⟩
  have hmem : μm ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
      (fun μs => (∑ i, (μs i).val) ≤ N) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [μm] using hdeg
  have hexp : Finsupp.equivFunOnFinite.symm (fun i => (μm i).val) = m := by
    ext i
    simp [μm, Finsupp.equivFunOnFinite]
  have huniq {μs : Fin n → Fin (N + 1)}
      (he : Finsupp.equivFunOnFinite.symm (fun i => (μs i).val) = m) : μs = μm := by
    funext i
    apply Fin.ext
    have hi := congrFun (congrArg Finsupp.equivFunOnFinite he) i
    simpa [Finsupp.equivFunOnFinite, μm] using hi
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single μm]
  · simp [hexp, μm]
  · intro μs hμs hne
    have hnot : Finsupp.equivFunOnFinite.symm (fun i => (μs i).val) ≠ m :=
      fun he => hne (huniq he)
    simp [hnot]
  · intro hnot
    exact (hnot hmem).elim

/- Proof sketch. Both `additiveBDriftProduct` and `residualDriftMajorant` are coefficients at
`μ` of products of two `finiteFastPolynomial`/`realFastPolynomial`s of degree `N = |μ|`; by
`MvPolynomial.coeff_mul` they are sums over `Finset.antidiagonal μ` (as finsupps), and for
`a + b = μ` both `a` and `b` have degree `≤ N`, so the truncated coefficients are the actual
ones (`ν ↦ deriv (fun u => t ν (x.1, u)) x.2`, `c ν x`, resp. `β`, `βc`). Then `norm_sum_le`,
`norm_mul`, `hprod` termwise (with `ν + ν' = μ` from the antidiagonal), and
`∏ s^ν * ∏ s^ν' = ∏ s^μ` (`pow_add`, `Finset.prod_mul_distrib`). -/
/-- A drift product is bounded by the drift majorant of bounds of the state derivatives and of
the balanced drift, scaled by the monomial of the fast scales, given termwise bounds of the
products. Source: `06-additive.tex:262–272,416–430`. -/
theorem norm_additiveBDriftProduct_le (S : AdditiveBSpec) (t c : AdditiveResidualCoefficients S)
    (μ : AdditiveFastIndex S) (x : AdditiveBPoint S) (s : Fin (S.left.count + S.right.count) → ℝ)
    (hs : ∀ j, 0 ≤ s j) (β βc : AdditiveFastIndex S → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hprod : ∀ ν ν', ν + ν' = μ →
      ‖deriv (fun u => t ν (x.1, u)) x.2‖ * ‖c ν' x‖ ≤ L * (β ν * βc ν') * ∏ j, s j ^ μ j) :
    ‖additiveBDriftProduct S t c μ x‖ ≤ (∏ j, s j ^ μ j) * (L * residualDriftMajorant S β βc μ) := by
  classical
  -- the antidiagonal facts: index splitting, degree bounds and coefficient extraction
  have key : ∀ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
      ((fun i => d.1 i) + (fun i => d.2 i) = μ) ∧
      ((finiteFastPolynomial (additiveFastDegree μ)
          (fun ν => deriv (fun u => t ν (x.1, u)) x.2)).coeff d.1
        = deriv (fun u => t (fun i => d.1 i) (x.1, u)) x.2) ∧
      ((finiteFastPolynomial (additiveFastDegree μ) (fun ν => c ν x)).coeff d.2
        = c (fun i => d.2 i) x) ∧
      ((realFastPolynomial (additiveFastDegree μ) β).coeff d.1 = β (fun i => d.1 i)) ∧
      ((realFastPolynomial (additiveFastDegree μ) βc).coeff d.2 = βc (fun i => d.2 i)) := by
    intro d hd
    have hadd : d.1 + d.2 = Finsupp.equivFunOnFinite.symm μ :=
      Finset.HasAntidiagonal.mem_antidiagonal.mp hd
    have hpt : ∀ i, d.1 i + d.2 i = μ i := by
      intro i
      have hi := congrArg (fun p : Fin (S.left.count + S.right.count) →₀ ℕ => p i) hadd
      simpa using hi
    have hsum : (∑ i, d.1 i) + ∑ i, d.2 i = additiveFastDegree μ := by
      calc (∑ i, d.1 i) + ∑ i, d.2 i = ∑ i, (d.1 i + d.2 i) := Finset.sum_add_distrib.symm
        _ = ∑ i, μ i := Finset.sum_congr rfl fun i _ => hpt i
        _ = additiveFastDegree μ := rfl
    have hd1 : (∑ i, d.1 i) ≤ additiveFastDegree μ := by omega
    have hd2 : (∑ i, d.2 i) ≤ additiveFastDegree μ := by omega
    refine ⟨funext hpt, ?_, ?_, ?_, ?_⟩
    · exact coeff_truncated_monomial_sum (fun ν => deriv (fun u => t ν (x.1, u)) x.2) d.1 hd1
    · exact coeff_truncated_monomial_sum (fun ν => c ν x) d.2 hd2
    · exact coeff_truncated_monomial_sum β d.1 hd1
    · exact coeff_truncated_monomial_sum βc d.2 hd2
  -- the termwise bound along the antidiagonal
  have hterm : ∀ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
      ‖(finiteFastPolynomial (additiveFastDegree μ)
          (fun ν => deriv (fun u => t ν (x.1, u)) x.2)).coeff d.1 *
        (finiteFastPolynomial (additiveFastDegree μ) (fun ν => c ν x)).coeff d.2‖ ≤
      L * (β (fun i => d.1 i) * βc (fun i => d.2 i)) * ∏ j, s j ^ μ j := by
    intro d hd
    obtain ⟨hidx, hct, hcc, -, -⟩ := key d hd
    rw [hct, hcc, norm_mul]
    exact hprod _ _ hidx
  -- the real majorant sum
  have hcoeffs : ∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        β (fun i => d.1 i) * βc (fun i => d.2 i) =
      ∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        (realFastPolynomial (additiveFastDegree μ) β).coeff d.1 *
        (realFastPolynomial (additiveFastDegree μ) βc).coeff d.2 :=
    Finset.sum_congr rfl fun d hd => by
      obtain ⟨-, -, -, hmb, hmc⟩ := key d hd
      rw [hmb, hmc]
  simp only [additiveBDriftProduct, MvPolynomial.coeff_mul]
  calc ‖∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
        (finiteFastPolynomial (additiveFastDegree μ)
          (fun ν => deriv (fun u => t ν (x.1, u)) x.2)).coeff d.1 *
        (finiteFastPolynomial (additiveFastDegree μ) (fun ν => c ν x)).coeff d.2‖
      ≤ ∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
          ‖(finiteFastPolynomial (additiveFastDegree μ)
            (fun ν => deriv (fun u => t ν (x.1, u)) x.2)).coeff d.1 *
            (finiteFastPolynomial (additiveFastDegree μ) (fun ν => c ν x)).coeff d.2‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
          L * (β (fun i => d.1 i) * βc (fun i => d.2 i)) * ∏ j, s j ^ μ j :=
        Finset.sum_le_sum hterm
    _ = (∏ j, s j ^ μ j) * (L * ∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
          β (fun i => d.1 i) * βc (fun i => d.2 i)) := by
        have h1 : ∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
              L * (β (fun i => d.1 i) * βc (fun i => d.2 i)) * ∏ j, s j ^ μ j =
            (∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
              L * (β (fun i => d.1 i) * βc (fun i => d.2 i))) * ∏ j, s j ^ μ j :=
          (Finset.sum_mul _ _ _).symm
        have h2 : ∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
              L * (β (fun i => d.1 i) * βc (fun i => d.2 i)) =
            L * ∑ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
              β (fun i => d.1 i) * βc (fun i => d.2 i) :=
          (Finset.mul_sum _ _ _).symm
        rw [h1, h2]
        ring
    _ = (∏ j, s j ^ μ j) * (L * residualDriftMajorant S β βc μ) := by
        simp only [residualDriftMajorant, MvPolynomial.coeff_mul]
        rw [hcoeffs]

end Hilbert16.AdditiveB
