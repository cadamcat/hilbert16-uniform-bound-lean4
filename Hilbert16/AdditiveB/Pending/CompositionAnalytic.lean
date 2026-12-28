import Hilbert16.AdditiveB.ResidualParts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveResidualCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.PrimitiveModels
/-! # The finite composition coefficients are analytic -/

noncomputable section

namespace Hilbert16.AdditiveB

open Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Let `𝒜 : Subring (AdditiveBPoint S → ℂ)` be the functions analytic on `U`
(closed under `+`, `*`, `-`, constants: `AnalyticOnNhd.add/mul/neg`, `analyticOnNhd_const`).
Build the same two finite polynomials with coefficients in `AdditiveBPoint S → ℂ`:
`F̂ := finiteFastPolynomial N (fun α => fun x => additiveBFieldTaylor … x α)`,
`T̂ := finiteFastPolynomial N (fun ν => t ν)` (over the commutative ring of functions), and
`P̂ := eval₂Hom C (fun i => if h : … then X ⟨i, h⟩ else T̂) F̂`. Evaluation at `x`
(`Pi.evalRingHom _ x`) commutes with `MvPolynomial.map`, `eval₂Hom` and `coeff`, so
`additiveBCompositionCoefficient … t μ x = (P̂.coeff μ') x`. All coefficients of `F̂`, `T̂` lie
in `𝒜`, hence so do all coefficients of `P̂` (induction over `MvPolynomial` with
`MvPolynomial.coeff_add/coeff_mul`, or work in `MvPolynomial (Fin n) 𝒜` and map by `𝒜.subtype`). -/
private theorem analyticOnNhd_coeff_finiteFastPolynomial_local {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} (N : ℕ)
    (c : (Fin n → ℕ) → E → ℂ) (hc : ∀ ν, AnalyticOnNhd ℂ (c ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (finiteFastPolynomial N (fun ν => c ν x)).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ ν ∈ (Finset.univ : Finset (Fin n → Fin (N + 1))).filter
          (fun ν => (∑ i, (ν i).val) ≤ N),
        fun x => if Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
          then c (fun i => (ν i).val) x else 0) V := by
    apply Finset.analyticOnNhd_sum
    intro ν hν
    by_cases h : Finsupp.equivFunOnFinite.symm (fun i => (ν i).val) = m
    · simpa [h] using hc (fun i => (ν i).val)
    · simpa [h] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
  simpa only [finiteFastPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    ← Finset.sum_fn] using hsum

private theorem analyticOnNhd_coeff_mul_family_local {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E}
    (P Q : E → MvPolynomial (Fin n) ℂ)
    (hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) V)
    (hQ : ∀ k, AnalyticOnNhd ℂ (fun x => (Q x).coeff k) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ (fun x => (P x * Q x).coeff m) V := by
  classical
  have hsum : AnalyticOnNhd ℂ
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        fun x => (P x).coeff p.1 * (Q x).coeff p.2) V := by
    apply Finset.analyticOnNhd_sum
    intro p hp
    exact (hP p.1).mul (hQ p.2)
  simpa only [← Finset.sum_fn, MvPolynomial.coeff_mul] using hsum

private theorem eval₂Hom_fastLast_monomial {n : ℕ}
    (P : MvPolynomial (Fin n) ℂ) (g : Fin (n + 1) → MvPolynomial (Fin n) ℂ)
    (hg : ∀ i, g (Fin.castSucc i) = MvPolynomial.X i)
    (hlast : g (Fin.last n) = P) (ν : Fin (n + 1) →₀ ℕ) (c : ℂ) :
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
      MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))) c *
        P ^ ν (Fin.last n) := by
  classical
  let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
  have hmon : MvPolynomial.monomial fast c =
      MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i) := by
    rw [MvPolynomial.monomial_eq]
    rw [Finsupp.prod_fintype fast (fun i e => MvPolynomial.X i ^ e) (by intro i; simp)]
    simp [fast, Finsupp.equivFunOnFinite]
  calc
    MvPolynomial.eval₂Hom MvPolynomial.C g (MvPolynomial.monomial ν c) =
        MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          P ^ ν (Fin.last n) := by
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial]
      rw [Finsupp.prod_fintype ν (fun i e => g i ^ e) (by intro i; simp)]
      rw [Fin.prod_univ_castSucc]
      simp only [hg, hlast]
      ac_rfl
    _ = MvPolynomial.monomial fast c * P ^ ν (Fin.last n) := by rw [← hmon]

private theorem analyticOnNhd_coeff_eval₂_fastLast_local {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {V : Set E} (N : ℕ)
    (w : (Fin (n + 1) → ℕ) → E → ℂ) (τ : (Fin n → ℕ) → E → ℂ)
    (hw : ∀ ν, AnalyticOnNhd ℂ (w ν) V) (hτ : ∀ ν, AnalyticOnNhd ℂ (τ ν) V)
    (m : Fin n →₀ ℕ) :
    AnalyticOnNhd ℂ
      (fun x =>
        let P := finiteFastPolynomial N (fun ν => τ ν x)
        let g := fun i : Fin (n + 1) =>
          if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P
        (MvPolynomial.eval₂Hom MvPolynomial.C g
          (finiteFastPolynomial N (fun ν => w ν x))).coeff m) V := by
  classical
  let P : E → MvPolynomial (Fin n) ℂ := fun x =>
    finiteFastPolynomial N (fun ν => τ ν x)
  have hP : ∀ k, AnalyticOnNhd ℂ (fun x => (P x).coeff k) V := by
    intro k
    exact analyticOnNhd_coeff_finiteFastPolynomial_local N τ hτ k
  have hpow : ∀ j k, AnalyticOnNhd ℂ (fun x => ((P x) ^ j).coeff k) V := by
    intro j
    induction j with
    | zero =>
        intro k
        simpa using (analyticOnNhd_const :
          AnalyticOnNhd ℂ (fun _ : E => ((1 : MvPolynomial (Fin n) ℂ).coeff k)) V)
    | succ j ih =>
        intro k
        simpa only [pow_succ] using
          (analyticOnNhd_coeff_mul_family_local (fun x => (P x) ^ j) P ih hP k)
  let s : Finset (Fin (n + 1) → Fin (N + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) → Fin (N + 1))).filter
      (fun ν => (∑ i, (ν i).val) ≤ N)
  let g : E → Fin (n + 1) → MvPolynomial (Fin n) ℂ := fun x i =>
    if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else P x
  have hg (x : E) (i : Fin n) : g x (Fin.castSucc i) = MvPolynomial.X i := by
    simp [g]
  have hlast (x : E) : g x (Fin.last n) = P x := by
    simp [g]
  have hterm (ν : Fin (n + 1) → ℕ) : AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x))).coeff m) V := by
    let fast := Finsupp.equivFunOnFinite.symm (fun i => ν (Fin.castSucc i))
    have hmono : ∀ k, AnalyticOnNhd ℂ
        (fun x => (MvPolynomial.monomial fast (w ν x)).coeff k) V := by
      intro k
      by_cases hk : fast = k
      · simpa [hk] using hw ν
      · simpa [hk] using (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : E => (0 : ℂ)) V)
    have heval : ∀ x,
        MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ν) (w ν x)) =
        MvPolynomial.monomial fast (w ν x) * (P x) ^ ν (Fin.last n) := by
      intro x
      simpa [fast] using
        (eval₂Hom_fastLast_monomial (P x) (g x) (hg x) (hlast x)
          (Finsupp.equivFunOnFinite.symm ν) (w ν x))
    have hmul := analyticOnNhd_coeff_mul_family_local
      (fun x => MvPolynomial.monomial fast (w ν x))
      (fun x => (P x) ^ ν (Fin.last n)) hmono (hpow _ ) m
    simpa only [← heval] using hmul
  have hsum : AnalyticOnNhd ℂ
      (fun x => (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
        (finiteFastPolynomial N (fun ν => w ν x))).coeff m) V := by
    change AnalyticOnNhd ℂ
      (fun x =>
        (MvPolynomial.eval₂Hom MvPolynomial.C (g x)
          (∑ ν ∈ s, MvPolynomial.monomial
            (Finsupp.equivFunOnFinite.symm (fun i => (ν i).val))
            (w (fun i => (ν i).val) x))).coeff m) V
    simp only [map_sum, MvPolynomial.coeff_sum, ← Finset.sum_fn]
    apply Finset.analyticOnNhd_sum
    intro ν hν
    exact hterm (fun i => (ν i).val)
  simpa only [P, g] using hsum

/-- The exact finite coefficient of the composed field is analytic wherever the field Taylor
coefficients and the transformation coefficients are. Source: `06-additive.tex:255–264`. -/
theorem analyticOnNhd_additiveBCompositionCoefficient (G : AdditiveLateralGeometry)
    (S : AdditiveBSpec) (upper : Bool) (q R : ℝ) {U : Set (AdditiveBPoint S)}
    (t : AdditiveResidualCoefficients S) (μ : AdditiveFastIndex S)
    (hF : ∀ α, AnalyticOnNhd ℂ (fun x => additiveBFieldTaylor G S upper q R x α) U)
    (ht : ∀ ν, AnalyticOnNhd ℂ (t ν) U) :
    AnalyticOnNhd ℂ (additiveBCompositionCoefficient G S upper q R t μ) U := by
  let N := additiveFastDegree μ
  exact analyticOnNhd_coeff_eval₂_fastLast_local N
    (fun α x => additiveBFieldTaylor G S upper q R x α)
    (fun ν x => t ν x) hF ht (Finsupp.equivFunOnFinite.symm μ)

end Hilbert16.AdditiveB
