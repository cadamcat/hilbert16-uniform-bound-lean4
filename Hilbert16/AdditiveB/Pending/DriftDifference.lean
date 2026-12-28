import Hilbert16.AdditiveB.ComparisonDefs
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
/-! # The majorant of a difference of two drift products -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open scoped BigOperators
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The derivative respects subtraction, derived from the little-o definition. -/
private theorem deriv_sub_from_differentiableAt {f g : ℂ → ℂ} {x : ℂ}
    (hf : DifferentiableAt ℂ f x) (hg : DifferentiableAt ℂ g x) :
    deriv (fun z => f z - g z) x = deriv f x - deriv g x := by
  let f' := deriv f x
  let g' := deriv g x
  have hff : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℂ f') x :=
    hf.hasDerivAt.hasFDerivAt
  have hgg : HasFDerivAt g (ContinuousLinearMap.toSpanSingleton ℂ g') x :=
    hg.hasDerivAt.hasFDerivAt
  have hsum := hff.isLittleOTVS.add hgg.isLittleOTVS.neg_left
  have hsub : HasFDerivAt (fun z => f z - g z)
      (ContinuousLinearMap.toSpanSingleton ℂ f' - ContinuousLinearMap.toSpanSingleton ℂ g') x := by
    apply HasFDerivAt.of_isLittleOTVS
    convert hsum using 1
    ext z
    simp [ContinuousLinearMap.toSpanSingleton]
    ring
  have hspan : ContinuousLinearMap.toSpanSingleton ℂ f' - ContinuousLinearMap.toSpanSingleton ℂ g' =
      ContinuousLinearMap.toSpanSingleton ℂ (f' - g') := by
    ext
    simp [ContinuousLinearMap.toSpanSingleton]
  have hderiv : HasDerivAt (fun z => f z - g z) (f' - g') x := by
    rw [hasDerivAt_iff_hasFDerivAt]
    exact hspan ▸ hsub
  exact hderiv.deriv

/-- Extract a coefficient from a total-degree truncation. -/
private theorem coeff_truncated_monomial_sum_local {n : ℕ} {R : Type*} [CommSemiring R]
    {N : ℕ} (c : (Fin n → ℕ) → R) (m : Fin n →₀ ℕ) (hdeg : (∑ i, m i) ≤ N) :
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

/-- The finite-convolution norm estimate from termwise product bounds. -/
private theorem norm_additiveBDriftProduct_le_local (S : AdditiveBSpec)
    (t c : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S) (x : AdditiveBPoint S)
    (s : Fin (S.left.count + S.right.count) → ℝ)
    (β βc : AdditiveFastIndex S → ℝ) (L : ℝ)
    (hprod : ∀ ν ν', ν + ν' = μ →
      ‖deriv (fun u => t ν (x.1, u)) x.2‖ * ‖c ν' x‖ ≤
        L * (β ν * βc ν') * ∏ j, s j ^ μ j) :
    ‖additiveBDriftProduct S t c μ x‖ ≤
      (∏ j, s j ^ μ j) * (L * residualDriftMajorant S β βc μ) := by
  classical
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
    · exact coeff_truncated_monomial_sum_local
        (fun ν => deriv (fun u => t ν (x.1, u)) x.2) d.1 hd1
    · exact coeff_truncated_monomial_sum_local (fun ν => c ν x) d.2 hd2
    · exact coeff_truncated_monomial_sum_local β d.1 hd1
    · exact coeff_truncated_monomial_sum_local βc d.2 hd2
  have hterm : ∀ d ∈ Finset.antidiagonal (Finsupp.equivFunOnFinite.symm μ),
      ‖(finiteFastPolynomial (additiveFastDegree μ)
          (fun ν => deriv (fun u => t ν (x.1, u)) x.2)).coeff d.1 *
        (finiteFastPolynomial (additiveFastDegree μ) (fun ν => c ν x)).coeff d.2‖ ≤
      L * (β (fun i => d.1 i) * βc (fun i => d.2 i)) * ∏ j, s j ^ μ j := by
    intro d hd
    obtain ⟨hidx, hct, hcc, -, -⟩ := key d hd
    rw [hct, hcc, norm_mul]
    exact hprod _ _ hidx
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

/- Proof sketch. `additiveBDriftProduct` is the coefficient of a product of two polynomials,
bilinear in the two coefficient families; differentiability gives the subtraction rule for the
state derivative,
`drift(t, c) - drift(t', c') = drift(t - t', c) + drift(t', c - c')`, where `t - t'` and `c - c'`
are the pointwise differences of the families. Apply the proved
finite-convolution norm estimate above to each part, with
`(δ, βc, L)` and `(β', δc, 1)`, and add. -/
/-- A difference of two drift products is bounded by the drift majorants of the state-derivative
differences against the drift majorant, and of the second state-derivative majorant against
the drift differences. Source: `06-additive.tex:262–265,594–604`. -/
theorem norm_additiveBDriftProduct_sub_le (S : AdditiveBSpec)
    (t c t' c' : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S) (x : AdditiveBPoint S)
    (s : Fin (S.left.count + S.right.count) → ℝ) (hs : ∀ j, 0 ≤ s j)
    (δ βc β' δc : AdditiveFastIndex S → ℝ) (hδ : ∀ ν, 0 ≤ δ ν) (hβc : ∀ ν, 0 ≤ βc ν)
    (hβ' : ∀ ν, 0 ≤ β' ν) (hδc : ∀ ν, 0 ≤ δc ν) (L : ℝ) (hL : 0 ≤ L)
    (hd : ∀ ν, DifferentiableAt ℂ (fun u => t ν (x.1, u)) x.2 ∧
      DifferentiableAt ℂ (fun u => t' ν (x.1, u)) x.2)
    (h₁ : ∀ ν ν', ν + ν' = μ →
      ‖deriv (fun u => t ν (x.1, u) - t' ν (x.1, u)) x.2‖ * ‖c ν' x‖ ≤
        L * (δ ν * βc ν') * ∏ j, s j ^ μ j)
    (h₂ : ∀ ν ν', ν + ν' = μ →
      ‖deriv (fun u => t' ν (x.1, u)) x.2‖ * ‖c ν' x - c' ν' x‖ ≤
        (β' ν * δc ν') * ∏ j, s j ^ μ j) :
    ‖additiveBDriftProduct S t c μ x - additiveBDriftProduct S t' c' μ x‖ ≤
      (∏ j, s j ^ μ j) *
        (L * residualDriftMajorant S δ βc μ + residualDriftMajorant S β' δc μ) := by
  classical
  let N := additiveFastDegree μ
  let dt : AdditiveResidualCoefficients S := fun ν y =>
    deriv (fun u => t ν (y.1, u)) y.2
  let dt' : AdditiveResidualCoefficients S := fun ν y =>
    deriv (fun u => t' ν (y.1, u)) y.2
  let dsub : AdditiveResidualCoefficients S := fun ν y =>
    deriv (fun u => t ν (y.1, u) - t' ν (y.1, u)) y.2
  let cp : AdditiveResidualCoefficients S := c
  let csub : AdditiveResidualCoefficients S := fun ν y => c ν y - c' ν y
  have hdsub : (fun ν => dsub ν x) = fun ν => dt ν x - dt' ν x := by
    funext ν
    simp only [dsub, dt, dt']
    exact deriv_sub_from_differentiableAt (hd ν).1 (hd ν).2
  have hpolyD : finiteFastPolynomial N (fun ν => dsub ν x) =
      finiteFastPolynomial N (fun ν => dt ν x) - finiteFastPolynomial N (fun ν => dt' ν x) := by
    rw [hdsub]
    simp [finiteFastPolynomial, Finset.sum_sub_distrib]
  have hpolyC : finiteFastPolynomial N (fun ν => csub ν x) =
      finiteFastPolynomial N (fun ν => cp ν x) - finiteFastPolynomial N (fun ν => c' ν x) := by
    simp [csub, cp, finiteFastPolynomial, Finset.sum_sub_distrib]
  have hdecomp : additiveBDriftProduct S t c μ x - additiveBDriftProduct S t' c' μ x =
      additiveBDriftProduct S (fun ν y => t ν y - t' ν y) c μ x +
        additiveBDriftProduct S t' (fun ν y => c ν y - c' ν y) μ x := by
    simp only [additiveBDriftProduct]
    rw [hpolyD, hpolyC]
    have hpoly :
        (finiteFastPolynomial N (fun ν => dt ν x) *
          finiteFastPolynomial N (fun ν => cp ν x) -
          finiteFastPolynomial N (fun ν => dt' ν x) *
            finiteFastPolynomial N (fun ν => c' ν x)) =
        (finiteFastPolynomial N (fun ν => dt ν x) -
          finiteFastPolynomial N (fun ν => dt' ν x)) *
            finiteFastPolynomial N (fun ν => cp ν x) +
          finiteFastPolynomial N (fun ν => dt' ν x) *
            (finiteFastPolynomial N (fun ν => cp ν x) -
              finiteFastPolynomial N (fun ν => c' ν x)) := by ring
    simpa only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
      Finsupp.sub_apply, Finsupp.add_apply, dt, dt', cp] using
      congrArg (fun P : MvPolynomial (Fin (S.left.count + S.right.count)) ℂ =>
        P.coeff (Finsupp.equivFunOnFinite.symm μ)) hpoly
  have hfirst := norm_additiveBDriftProduct_le_local S
    (fun ν y => t ν y - t' ν y) c μ x s δ βc L h₁
  have h₂' : ∀ ν ν', ν + ν' = μ →
      ‖deriv (fun u => t' ν (x.1, u)) x.2‖ * ‖(fun ν' => c ν' x - c' ν' x) ν'‖ ≤
        (1 : ℝ) * (β' ν * δc ν') * ∏ j, s j ^ μ j := by
    intro ν ν' hν
    simpa using h₂ ν ν' hν
  have hsecond := norm_additiveBDriftProduct_le_local S t'
    (fun ν y => c ν y - c' ν y) μ x s β' δc 1 h₂'
  calc
    ‖additiveBDriftProduct S t c μ x - additiveBDriftProduct S t' c' μ x‖ =
        ‖additiveBDriftProduct S (fun ν y => t ν y - t' ν y) c μ x +
          additiveBDriftProduct S t' (fun ν y => c ν y - c' ν y) μ x‖ := by rw [hdecomp]
    _ ≤ ‖additiveBDriftProduct S (fun ν y => t ν y - t' ν y) c μ x‖ +
        ‖additiveBDriftProduct S t' (fun ν y => c ν y - c' ν y) μ x‖ := norm_add_le _ _
    _ ≤ (∏ j, s j ^ μ j) * (L * residualDriftMajorant S δ βc μ) +
        (∏ j, s j ^ μ j) * (1 * residualDriftMajorant S β' δc μ) := add_le_add hfirst hsecond
    _ = (∏ j, s j ^ μ j) *
        (L * residualDriftMajorant S δ βc μ + residualDriftMajorant S β' δc μ) := by ring

end Hilbert16.AdditiveB
