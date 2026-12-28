import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.ArgumentRemainder
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoordinateJet
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticRecenter
/-! # Finite exponent series and the transition identity

Coefficients of finite products of finite exponent series are finite sums over colored letter
sequences with the prescribed total. The map that keeps all but the last exponent coordinate
and weights by the exponential of the last coordinate times the current scale is an algebra
map, so it commutes with a finite Taylor polynomial. Combined with re-centering, this gives an
exact finite identity for the parent coefficient of a composed series minus the weighted
coefficients of the next layer.
Source: `04-calculus.tex:280–306,616–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Finset Hilbert16.Blueprint Hilbert16.AnalyticOperations
open Hilbert16.AnalyticOperations.ArgumentTaylor
open scoped BigOperators

/-! ## Letter series -/

section Series

variable {Γ : Type*} [AddCommMonoid Γ] [DecidableEq Γ] {s : ℕ}

/-- The finite series with coefficients `v` on the letters `L`. -/
def letterSeries (L : Finset Γ) (v : Γ → ℂ) : AddMonoidAlgebra ℂ Γ :=
  ∑ ν ∈ L, AddMonoidAlgebra.single ν (v ν)

theorem letterSeries_coeff (L : Finset Γ) (v : Γ → ℂ) (μ : Γ) :
    (letterSeries L v).coeff μ = if μ ∈ L then v μ else 0 := by
  unfold letterSeries
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq',
    Finset.sum_ite_eq]

/-- A series with coefficients vanishing off finitely many letters is the letter series on
them. -/
theorem eq_letterSeries (Q : AddMonoidAlgebra ℂ Γ) (Λ : Finset Γ)
    (hQ : ∀ l ∉ Λ, Q.coeff l = 0) : Q = letterSeries Λ Q.coeff := by
  apply AddMonoidAlgebra.ext
  ext l
  rw [letterSeries_coeff]
  by_cases hl : l ∈ Λ
  · rw [if_pos hl]
  · rw [if_neg hl, hQ l hl]

/-- **Coefficients of finite products.** -/
theorem prod_letterSeries_coeff {p : ℕ} (L : Fin p → Finset Γ) (v : Fin p → Γ → ℂ) (μ : Γ) :
    (∏ q, letterSeries (L q) (v q)).coeff μ =
      ∑ ν ∈ Fintype.piFinset L, if ∑ q, ν q = μ then ∏ q, v q (ν q) else 0 := by
  unfold letterSeries
  rw [Finset.prod_univ_sum]
  simp only [AddMonoidAlgebra.prod_single]
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply]
  apply Finset.sum_congr rfl
  intro ν _
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem algebraMap_mul_coeff (r : ℂ) (P : AddMonoidAlgebra ℂ Γ) (μ : Γ) :
    (algebraMap ℂ (AddMonoidAlgebra ℂ Γ) r * P).coeff μ = r * P.coeff μ := by
  rw [← Algebra.smul_def, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

theorem algebraMap_coeff (r : ℂ) (μ : Γ) :
    (algebraMap ℂ (AddMonoidAlgebra ℂ Γ) r).coeff μ = if 0 = μ then r else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The coefficients of a finite Taylor polynomial in letter series. -/
theorem polyAlg_letterSeries_coeff (N : ℕ) (f : ComplexSpace s → ℂ) (y : ComplexSpace s)
    (L : Fin s → Finset Γ) (v : Fin s → Γ → ℂ) (μ : Γ) :
    (polyAlg N f y (fun i => letterSeries (L i) (v i))).coeff μ =
      ∑ p ∈ range N, (1 / (p.factorial : ℂ)) * ∑ col : Fin p → Fin s,
        analyticCoordinateJet (List.ofFn col) f y *
          ∑ ν ∈ Fintype.piFinset (fun q => L (col q)),
            if ∑ q, ν q = μ then ∏ q, v (col q) (ν q) else 0 := by
  unfold polyAlg
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  apply Finset.sum_congr rfl
  intro col _
  congr 1
  exact prod_letterSeries_coeff (fun q => L (col q)) (fun q => v (col q)) μ

/-- All totals of fewer than `N` colored letters. -/
def letterSums (L : Fin s → Finset Γ) (N : ℕ) : Finset Γ :=
  (range N).biUnion fun p => (univ : Finset (Fin p → Fin s)).biUnion fun col =>
    (Fintype.piFinset fun q => L (col q)).image fun ν => ∑ q, ν q

theorem mem_letterSums {L : Fin s → Finset Γ} {N p : ℕ} (hp : p < N) (col : Fin p → Fin s)
    {ν : Fin p → Γ} (hν : ν ∈ Fintype.piFinset fun q => L (col q)) :
    ∑ q, ν q ∈ letterSums L N := by
  simp only [letterSums, mem_biUnion, mem_image, mem_univ, true_and, mem_range]
  exact ⟨p, hp, col, ν, hν, rfl⟩

theorem polyAlg_letterSeries_coeff_eq_zero (N : ℕ) (f : ComplexSpace s → ℂ) (y : ComplexSpace s)
    (L : Fin s → Finset Γ) (v : Fin s → Γ → ℂ) {μ : Γ} (hμ : μ ∉ letterSums L N) :
    (polyAlg N f y (fun i => letterSeries (L i) (v i))).coeff μ = 0 := by
  rw [polyAlg_letterSeries_coeff]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.sum_eq_zero, mul_zero]
  intro col _
  rw [Finset.sum_eq_zero, mul_zero]
  intro ν hν
  rw [if_neg]
  intro hsum
  exact hμ (by rw [← hsum]; exact mem_letterSums (Finset.mem_range.mp hp) col hν)

end Series

/-! ## The scale map -/

section Scale

variable {Γ Γ' : Type*} [AddCommMonoid Γ] [AddCommMonoid Γ'] [DecidableEq Γ] [DecidableEq Γ']
  {s : ℕ} (π : Γ' →+ Γ) (c : Γ' →+ ℝ) (Z : ℂ)

/-- Keep the projected exponent and weight by the exponential of the scalar exponent. -/
def scaleChar : Multiplicative Γ' →* AddMonoidAlgebra ℂ Γ where
  toFun l := AddMonoidAlgebra.single (π l.toAdd) (Complex.exp (-(c l.toAdd : ℂ) * Z))
  map_one' := by
    simp only [toAdd_one, map_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
    exact AddMonoidAlgebra.one_def.symm
  map_mul' l l' := by
    simp only [toAdd_mul, map_add, AddMonoidAlgebra.single_mul_single, Complex.ofReal_add]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    ring

/-- The scale map, an algebra map. -/
def scaleMap : AddMonoidAlgebra ℂ Γ' →ₐ[ℂ] AddMonoidAlgebra ℂ Γ :=
  AddMonoidAlgebra.lift ℂ (AddMonoidAlgebra ℂ Γ) Γ' (scaleChar π c Z)

theorem scaleMap_single (l : Γ') (r : ℂ) :
    scaleMap π c Z (AddMonoidAlgebra.single l r) =
      AddMonoidAlgebra.single (π l) (Complex.exp (-(c l : ℂ) * Z) * r) := by
  rw [scaleMap, AddMonoidAlgebra.lift_single]
  change r • AddMonoidAlgebra.single (π l) (Complex.exp (-(c l : ℂ) * Z)) = _
  rw [AddMonoidAlgebra.smul_single', mul_comm r]

theorem scaleMap_polyAlg (N : ℕ) (f : ComplexSpace s → ℂ) (y : ComplexSpace s)
    (V : Fin s → AddMonoidAlgebra ℂ Γ') :
    scaleMap π c Z (polyAlg N f y V) = polyAlg N f y (fun i => scaleMap π c Z (V i)) := by
  unfold polyAlg
  simp only [map_sum, map_smul, map_prod]

/-- The coefficient of the scale map is the weighted sum over the fiber of the projection. -/
theorem scaleMap_coeff (Q : AddMonoidAlgebra ℂ Γ') (Λ : Finset Γ')
    (hQ : ∀ l ∉ Λ, Q.coeff l = 0) (μ : Γ) :
    (scaleMap π c Z Q).coeff μ =
      ∑ l ∈ Λ.filter (fun l => π l = μ), Complex.exp (-(c l : ℂ) * Z) * Q.coeff l := by
  conv_lhs => rw [eq_letterSeries Q Λ hQ]
  unfold letterSeries
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  rw [scaleMap_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- The zero-projection part of a weighted letter series. -/
def scaleShift (L' : Finset Γ') (a : Γ' → ℂ) : ℂ :=
  ∑ l ∈ L'.filter (fun l => π l = 0), Complex.exp (-(c l : ℂ) * Z) * a l

/-- The weighted coefficient of a projected letter. -/
def scaleFiber (L' : Finset Γ') (a : Γ' → ℂ) (ν : Γ) : ℂ :=
  ∑ l ∈ L'.filter (fun l => π l = ν), Complex.exp (-(c l : ℂ) * Z) * a l

/-- The scale map splits a letter series into a scalar shift and a letter series on the
projected letters. -/
theorem scaleMap_letterSeries (L' : Finset Γ') (a : Γ' → ℂ) (L : Finset Γ)
    (h0 : (0 : Γ) ∉ L) (hL : ∀ l ∈ L', π l ≠ 0 → π l ∈ L) :
    scaleMap π c Z (letterSeries L' a) =
      algebraMap ℂ (AddMonoidAlgebra ℂ Γ) (scaleShift π c Z L' a) +
        letterSeries L (scaleFiber π c Z L' a) := by
  apply AddMonoidAlgebra.ext
  ext μ
  have hQ : ∀ l ∉ L', (letterSeries L' a).coeff l = 0 := fun l hl => by
    rw [letterSeries_coeff, if_neg hl]
  rw [scaleMap_coeff π c Z _ L' hQ μ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    algebraMap_coeff, letterSeries_coeff]
  have hcoef : ∀ l ∈ L'.filter (fun l => π l = μ),
      Complex.exp (-(c l : ℂ) * Z) * (letterSeries L' a).coeff l =
        Complex.exp (-(c l : ℂ) * Z) * a l := fun l hl => by
    rw [letterSeries_coeff, if_pos (Finset.mem_filter.mp hl).1]
  rw [Finset.sum_congr rfl hcoef]
  by_cases hμ : (0 : Γ) = μ
  · subst hμ
    rw [if_pos rfl, if_neg h0, add_zero]
    rfl
  · rw [if_neg hμ, zero_add]
    by_cases hμL : μ ∈ L
    · rw [if_pos hμL]
      rfl
    · rw [if_neg hμL]
      apply Finset.sum_eq_zero
      intro l hl
      obtain ⟨hlL, hlμ⟩ := Finset.mem_filter.mp hl
      have hne : π l ≠ 0 := by rw [hlμ]; exact Ne.symm hμ
      have hmem := hL l hlL hne
      rw [hlμ] at hmem
      exact absurd hmem hμL

/-- **The transition identity.** The parent coefficient of a composed series minus the
weighted coefficients of the next layer over its fiber is a finite sum of two kinds of terms:
the change of each coordinate derivative of the operation from its Taylor polynomial at the
scalar shift, times a coefficient of a product of parent letter series; and that Taylor
polynomial times the change of the coefficient of the product when the parent letters are
replaced by the weighted next letters.
Source: `04-calculus.tex:280–306,616–652`. -/
theorem transition_identity (N : ℕ) {f : ComplexSpace s → ℂ} {y' : ComplexSpace s}
    (hf : AnalyticAt ℂ f y') (yj : ComplexSpace s)
    (L : Fin s → Finset Γ) (h0 : ∀ i, (0 : Γ) ∉ L i) (b : Fin s → Γ → ℂ)
    (L' : Fin s → Finset Γ') (a : Fin s → Γ' → ℂ)
    (hL : ∀ i, ∀ l ∈ L' i, π l ≠ 0 → π l ∈ L i) (μ : Γ) :
    (polyAlg N f yj (fun i => letterSeries (L i) (b i))).coeff μ -
        ∑ l ∈ (letterSums L' N).filter (fun l => π l = μ), Complex.exp (-(c l : ℂ) * Z) *
          (polyAlg N f y' (fun i => letterSeries (L' i) (a i))).coeff l =
      ∑ k ∈ range N, (1 / (k.factorial : ℂ)) * ∑ c₁ : Fin k → Fin s,
        ((analyticCoordinateJet (List.ofFn c₁) f yj -
            polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) y'
              (fun i => scaleShift π c Z (L' i) (a i))) *
            (∏ q, letterSeries (L (c₁ q)) (b (c₁ q))).coeff μ +
          polynomial (N - k) (analyticCoordinateJet (List.ofFn c₁) f) y'
              (fun i => scaleShift π c Z (L' i) (a i)) *
            ((∏ q, letterSeries (L (c₁ q)) (b (c₁ q))).coeff μ -
              (∏ q, letterSeries (L (c₁ q)) (scaleFiber π c Z (L' (c₁ q)) (a (c₁ q)))).coeff μ)) := by
  have hsplit : (fun i => scaleMap π c Z (letterSeries (L' i) (a i))) = fun i =>
      algebraMap ℂ (AddMonoidAlgebra ℂ Γ) (scaleShift π c Z (L' i) (a i)) +
        letterSeries (L i) (scaleFiber π c Z (L' i) (a i)) :=
    funext fun i => scaleMap_letterSeries π c Z (L' i) (a i) (L i) (h0 i) (hL i)
  rw [← scaleMap_coeff π c Z _ (letterSums L' N)
    (fun l hl => polyAlg_letterSeries_coeff_eq_zero N f y' L' a hl) μ,
    scaleMap_polyAlg, hsplit]
  rw [polyAlg_recenter N hf]
  unfold polyAlg
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, algebraMap_mul_coeff]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro c₁ _
  ring

end Scale

#print axioms prod_letterSeries_coeff
#print axioms polyAlg_letterSeries_coeff
#print axioms scaleMap_coeff
#print axioms scaleMap_letterSeries
#print axioms transition_identity

end Hilbert16.CleanRoom.PositiveAnalytic
