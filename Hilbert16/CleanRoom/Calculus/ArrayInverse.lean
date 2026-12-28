import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.HahnSeries.Summable
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorGerm
/-! # The inverse of a nonnegative matrix of arrays

A nonnegative array whose leading coefficient has the reciprocal `v` has as inverse `v` times the sum of the powers of
its positive part. Over functions `v` may be the pointwise reciprocal, which is a reciprocal on an open set only; the
product with the inverse is then one up to the factor `v d - 1`. A matrix of nonnegative arrays is inverted by its
adjugate. So the coefficient rules of a regular equation need one reciprocal, that of the ordinary Jacobian at the
zero prefix.
Source: `04-calculus.tex:356–402,968–977,1018–1049`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m : ℕ} {R : Type*} [CommRing R]

/-! ### Subrings of arrays -/

/-- The arrays with exponents in a submonoid. -/
def supportSubring (R : Type*) [CommRing R] (M : AddSubmonoid (FlagExponent m)) : Subring (CoefficientArray m R) where
  carrier := {X | ∀ ν, X.coeff ν ≠ 0 → ν ∈ M}
  zero_mem' _ h := (h rfl).elim
  one_mem' ν h := by
    rw [CoefficientArray.coeff_one] at h
    split_ifs at h with e
    · rw [e]
      exact M.zero_mem
    · exact (h rfl).elim
  add_mem' {X Y} hX hY ν h := by
    by_cases z : X.coeff ν = 0
    · refine hY ν fun z' => h ?_
      rw [CoefficientArray.coeff_add, Pi.add_apply, z, z', add_zero]
    · exact hX ν z
  neg_mem' {X} hX ν h := hX ν fun z => h (by rw [CoefficientArray.coeff_neg, Pi.neg_apply, z, neg_zero])
  mul_mem' {X Y} hX hY ν h := by
    obtain ⟨α, β, e, hα, hβ⟩ := coeff_mul_ne h
    rw [← e]
    exact M.add_mem (hX α hα) (hY β hβ)

theorem mem_supportSubring {M : AddSubmonoid (FlagExponent m)} {X : CoefficientArray m R} :
    X ∈ supportSubring R M ↔ ∀ ν, X.coeff ν ≠ 0 → ν ∈ M := Iff.rfl

/-- The arrays with coefficients in a subring. -/
def coefficientSubring (m : ℕ) (S : Subring R) : Subring (CoefficientArray m R) where
  carrier := {X | ∀ ν, X.coeff ν ∈ S}
  zero_mem' _ := S.zero_mem
  one_mem' ν := by
    rw [CoefficientArray.coeff_one]
    split_ifs
    · exact S.one_mem
    · exact S.zero_mem
  add_mem' {X Y} hX hY ν := by
    rw [CoefficientArray.coeff_add]
    exact S.add_mem (hX ν) (hY ν)
  neg_mem' {X} hX ν := by
    rw [CoefficientArray.coeff_neg]
    exact S.neg_mem (hX ν)
  mul_mem' {X Y} hX hY ν := by
    rw [CoefficientArray.coeff_mul]
    exact S.sum_mem fun p _ => S.mul_mem (hX _) (hY _)

theorem mem_coefficientSubring {S : Subring R} {X : CoefficientArray m R} :
    X ∈ coefficientSubring m S ↔ ∀ ν, X.coeff ν ∈ S := Iff.rfl

theorem constantHom_mem_support (M : AddSubmonoid (FlagExponent m)) (c : R) :
    CoefficientArray.constantHom m R c ∈ supportSubring R M := fun ν h => by
  rw [← monomial_zero_eq] at h
  have : ν = 0 := by
    by_contra ne
    exact h (monomial_ne _ ne)
  rw [this]
  exact M.zero_mem

theorem constantHom_mem_coefficient {S : Subring R} {c : R} (hc : c ∈ S) :
    CoefficientArray.constantHom m R c ∈ coefficientSubring m S := fun ν => by
  classical
  rw [CoefficientArray.coeff_constantHom]
  split_ifs
  · exact hc
  · exact S.zero_mem

/-- The nonnegative exponents. -/
def nonnegExponents (m : ℕ) : AddSubmonoid (FlagExponent m) where
  carrier := {ν | 0 ≤ ν}
  zero_mem' := le_rfl
  add_mem' h k := add_nonneg h k

/-- The exponents of depth `p`. -/
def cutExponents (m p : ℕ) : AddSubmonoid (FlagExponent m) where
  carrier := {ν | cut p ν = ν}
  zero_mem' := cut_zero p
  add_mem' {μ ν} h k := by
    change cut p (μ + ν) = μ + ν
    rw [cut_add, show cut p μ = μ from h, show cut p ν = ν from k]

/-- The exponents which start at the node `j` with a nonnegative entry. -/
def firstExponents (j : Fin m) : AddSubmonoid (FlagExponent m) where
  carrier := {ν | cut j.val ν = 0 ∧ 0 ≤ exponentCoordinates m ν j}
  zero_mem' := ⟨cut_zero _, (coordinates_zero j).ge⟩
  add_mem' {μ ν} h k := ⟨by rw [cut_add, h.1, k.1, add_zero], by rw [coordinates_add]; exact add_nonneg h.2 k.2⟩

abbrev Nonneg (X : CoefficientArray m R) : Prop := X ∈ supportSubring R (nonnegExponents m)

/-! ### The sum of the powers -/

section Powers

variable {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

theorem powers_coeff (x : HahnSeries Γ R) (hx : 0 < x.orderTop) (g : Γ) :
    ∃ N : Finset ℕ, (HahnSeries.SummableFamily.powers x).hsum.coeff g = ∑ n ∈ N, (x ^ n).coeff g :=
  ⟨_, (HahnSeries.SummableFamily.coeff_hsum_eq_sum).trans (Finset.sum_congr rfl fun n _ => by
    rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hx])⟩

theorem powers_support (x : HahnSeries Γ R) (hx : 0 < x.orderTop) (g : Γ)
    (h : (HahnSeries.SummableFamily.powers x).hsum.coeff g ≠ 0) : g ∈ AddSubmonoid.closure x.support := by
  obtain ⟨N, eq⟩ := powers_coeff x hx g
  rw [eq] at h
  obtain ⟨n, _, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact HahnSeries.SummableFamily.support_pow_subset_closure x n nz

end Powers

theorem pow_series (f : CoefficientArray m R) (n : ℕ) : (f ^ n).toHahnSeries = f.toHahnSeries ^ n :=
  _root_.map_pow CoefficientArray.toHahnSeriesHom f n

theorem orderTop_pos {f : CoefficientArray m R} (h : ∀ ν, f.coeff ν ≠ 0 → 0 < ν) : 0 < f.toHahnSeries.orderTop := by
  by_cases z : f.toHahnSeries = 0
  · rw [z, HahnSeries.orderTop_zero]
    exact WithTop.top_pos
  · exact (HahnSeries.zero_lt_orderTop_iff z).mpr (h _ fun e => z (HahnSeries.coeff_order_eq_zero.mp e))

/-- The sum of the powers of an array with positive exponents. -/
def geometric (f : CoefficientArray m R) (h : ∀ ν, f.coeff ν ≠ 0 → 0 < ν) : CoefficientArray m R where
  coeff := (HahnSeries.SummableFamily.powers f.toHahnSeries).hsum.coeff
  prefixLeftFinite := (f.prefixLeftFinite.addSubmonoid_closure h).mono fun ν hν =>
    powers_support f.toHahnSeries (orderTop_pos h) ν hν

theorem geometric_series (f : CoefficientArray m R) (h : ∀ ν, f.coeff ν ≠ 0 → 0 < ν) :
    (geometric f h).toHahnSeries = (HahnSeries.SummableFamily.powers f.toHahnSeries).hsum := rfl

theorem geometric_coeff (f : CoefficientArray m R) (h : ∀ ν, f.coeff ν ≠ 0 → 0 < ν) (ν : FlagExponent m) :
    ∃ N : Finset ℕ, (geometric f h).coeff ν = ∑ n ∈ N, (f ^ n).coeff ν := by
  obtain ⟨N, eq⟩ := powers_coeff f.toHahnSeries (orderTop_pos h) ν
  refine ⟨N, eq.trans (Finset.sum_congr rfl fun n _ => ?_)⟩
  rw [← pow_series]
  rfl

theorem one_sub_mul_geometric (f : CoefficientArray m R) (h : ∀ ν, f.coeff ν ≠ 0 → 0 < ν) :
    (1 - f) * geometric f h = 1 := by
  refine CoefficientArray.toHahnSeries_injective ?_
  rw [CoefficientArray.toHahnSeries_mul, CoefficientArray.toHahnSeries_one, sub_eq_add_neg, CoefficientArray.toHahnSeries_add,
    CoefficientArray.toHahnSeries_neg, CoefficientArray.toHahnSeries_one, ← sub_eq_add_neg, geometric_series]
  exact HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers (orderTop_pos h)

theorem geometric_support (M : AddSubmonoid (FlagExponent m)) {f : CoefficientArray m R}
    (h : ∀ ν, f.coeff ν ≠ 0 → 0 < ν) (hf : f ∈ supportSubring R M) : geometric f h ∈ supportSubring R M := by
  intro ν hν
  obtain ⟨N, eq⟩ := geometric_coeff f h ν
  rw [eq] at hν
  obtain ⟨n, _, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
  exact (supportSubring R M).pow_mem hf n ν nz

theorem geometric_coefficient {S : Subring R} {f : CoefficientArray m R} (h : ∀ ν, f.coeff ν ≠ 0 → 0 < ν)
    (hf : f ∈ coefficientSubring m S) : geometric f h ∈ coefficientSubring m S := by
  intro ν
  obtain ⟨N, eq⟩ := geometric_coeff f h ν
  rw [eq]
  exact S.sum_mem fun n _ => (coefficientSubring m S).pow_mem hf n ν

/-! ### The inverse of one array -/

/-- The positive part of an array, normalized by a reciprocal of the leading coefficient. -/
def positivePart (v : R) (d : CoefficientArray m R) : CoefficientArray m R :=
  CoefficientArray.constantHom m R v * (CoefficientArray.constantHom m R (d.coeff 0) - d)

theorem positivePart_pos (v : R) {d : CoefficientArray m R} (hd : Nonneg d) (ν : FlagExponent m)
    (hν : (positivePart v d).coeff ν ≠ 0) : 0 < ν := by
  classical
  rw [positivePart, coeff_const_mul, coeff_sub, CoefficientArray.coeff_constantHom] at hν
  split_ifs at hν with e
  · rw [e, sub_self, mul_zero] at hν
    exact (hν rfl).elim
  · refine lt_of_le_of_ne (hd ν fun z => hν ?_) (Ne.symm e)
    rw [z, sub_zero, mul_zero]

open Classical in
/-- The inverse of a nonnegative array, from a reciprocal of its leading coefficient.
Source: `04-calculus.tex:1018–1049`. -/
def arrayReciprocal (v : R) (d : CoefficientArray m R) : CoefficientArray m R :=
  if h : Nonneg d then CoefficientArray.constantHom m R v * geometric (positivePart v d) (positivePart_pos v h) else 0

theorem arrayReciprocal_of {v : R} {d : CoefficientArray m R} (h : Nonneg d) : arrayReciprocal v d =
    CoefficientArray.constantHom m R v * geometric (positivePart v d) (positivePart_pos v h) := by
  classical
  exact dite_eq_left h

/-- The product with the inverse is one up to the factor `v d - 1`. -/
theorem mul_arrayReciprocal (v : R) {d : CoefficientArray m R} (h : Nonneg d) : d * arrayReciprocal v d =
    1 + CoefficientArray.constantHom m R (v * d.coeff 0 - 1) * geometric (positivePart v d) (positivePart_pos v h) := by
  have key := one_sub_mul_geometric (positivePart v d) (positivePart_pos v h)
  rw [arrayReciprocal_of h, _root_.map_sub, _root_.map_mul, _root_.map_one]
  have e : CoefficientArray.constantHom m R v * d =
      CoefficientArray.constantHom m R v * CoefficientArray.constantHom m R (d.coeff 0) - positivePart v d := by
    rw [positivePart]
    ring
  linear_combination key + geometric (positivePart v d) (positivePart_pos v h) * e

theorem mul_arrayReciprocal_one {v : R} {d : CoefficientArray m R} (h : Nonneg d) (hv : v * d.coeff 0 = 1) :
    d * arrayReciprocal v d = 1 := by
  rw [mul_arrayReciprocal v h, hv, sub_self, _root_.map_zero, zero_mul, add_zero]

/-- Where the reciprocal is idempotent, the inverse keeps its factor. -/
theorem arrayReciprocal_keep {v : R} (d : CoefficientArray m R) (hv : v * d.coeff 0 * v = v) (ν : FlagExponent m) :
    v * d.coeff 0 * (arrayReciprocal v d).coeff ν = (arrayReciprocal v d).coeff ν := by
  by_cases h : Nonneg d
  · rw [arrayReciprocal_of h, coeff_const_mul, ← mul_assoc, hv]
  · classical
    rw [show arrayReciprocal v d = 0 from dite_eq_right h, CoefficientArray.coeff_zero, Pi.zero_apply, mul_zero]

theorem arrayReciprocal_support (M : AddSubmonoid (FlagExponent m)) (v : R) {d : CoefficientArray m R}
    (hd : d ∈ supportSubring R M) : arrayReciprocal v d ∈ supportSubring R M := by
  by_cases h : Nonneg d
  · rw [arrayReciprocal_of h]
    exact (supportSubring R M).mul_mem (constantHom_mem_support M v) (geometric_support M _ ((supportSubring R M).mul_mem
      (constantHom_mem_support M v) ((supportSubring R M).sub_mem (constantHom_mem_support M _) hd)))
  · classical
    rw [show arrayReciprocal v d = 0 from dite_eq_right h]
    exact (supportSubring R M).zero_mem

theorem arrayReciprocal_coefficient {S : Subring R} {v : R} (hv : v ∈ S) {d : CoefficientArray m R}
    (hd : d ∈ coefficientSubring m S) : arrayReciprocal v d ∈ coefficientSubring m S := by
  by_cases h : Nonneg d
  · rw [arrayReciprocal_of h]
    exact (coefficientSubring m S).mul_mem (constantHom_mem_coefficient hv) (geometric_coefficient _
      ((coefficientSubring m S).mul_mem (constantHom_mem_coefficient hv)
        ((coefficientSubring m S).sub_mem (constantHom_mem_coefficient (hd 0)) hd)))
  · classical
    rw [show arrayReciprocal v d = 0 from dite_eq_right h]
    exact (coefficientSubring m S).zero_mem

/-! ### Leading coefficients -/

theorem nonneg_antisymm {α β : FlagExponent m} (hα : 0 ≤ α) (hβ : 0 ≤ β) (e : α + β = 0) : α = 0 ∧ β = 0 := by
  have h1 : α = 0 := le_antisymm (by rw [← e]; exact le_add_of_nonneg_right hβ) hα
  exact ⟨h1, by rwa [h1, zero_add] at e⟩

/-- The leading coefficient of nonnegative arrays. -/
def zeroCoefficient (m : ℕ) (R : Type*) [CommRing R] : supportSubring R (nonnegExponents m) →+* R where
  toFun X := X.val.coeff 0
  map_one' := by
    change (1 : CoefficientArray m R).coeff 0 = 1
    rw [CoefficientArray.coeff_one, ite_eq_left rfl]
  map_mul' X Y := coeff_mul_one X.val Y.val (add_zero 0) fun α β e hα hβ =>
    nonneg_antisymm (X.property α hα) (Y.property β hβ) e
  map_zero' := rfl
  map_add' X Y := rfl

/-- The determinant and the adjugate of a matrix with entries in a subring. -/
theorem det_mem {q : ℕ} {B : Type*} [CommRing B] (S : Subring B) {M : Matrix (Fin q) (Fin q) B} (h : ∀ r l, M r l ∈ S) :
    M.det ∈ S := by
  have e := S.subtype.map_det (Matrix.of fun r l => (⟨M r l, h r l⟩ : S))
  rw [show S.subtype.mapMatrix (Matrix.of fun r l => (⟨M r l, h r l⟩ : S)) = M from rfl] at e
  rw [← e]
  exact Subtype.property _

theorem adjugate_mem {q : ℕ} {B : Type*} [CommRing B] (S : Subring B) {M : Matrix (Fin q) (Fin q) B}
    (h : ∀ r l, M r l ∈ S) (r l : Fin q) : M.adjugate r l ∈ S := by
  have e := S.subtype.map_adjugate (Matrix.of fun r l => (⟨M r l, h r l⟩ : S))
  rw [show S.subtype.mapMatrix (Matrix.of fun r l => (⟨M r l, h r l⟩ : S)) = M from rfl] at e
  rw [← e]
  exact Subtype.property _

theorem det_leading {q : ℕ} {M : Matrix (Fin q) (Fin q) (CoefficientArray m R)} (h : ∀ r l, Nonneg (M r l)) :
    M.det.coeff 0 = Matrix.det fun r l => (M r l).coeff 0 := by
  have e := (supportSubring R (nonnegExponents m)).subtype.map_det (Matrix.of fun r l => ⟨M r l, h r l⟩)
  rw [show (supportSubring R (nonnegExponents m)).subtype.mapMatrix (Matrix.of fun r l => ⟨M r l, h r l⟩) = M from rfl] at e
  rw [← e]
  exact RingHom.map_det (zeroCoefficient m R) (Matrix.of fun r l => ⟨M r l, h r l⟩)

/-! ### The inverse of a matrix -/

/-- The inverse of a matrix of nonnegative arrays, from a reciprocal of the leading determinant.
Source: `04-calculus.tex:968–977,1018–1049`. -/
def matrixReciprocal {q : ℕ} (v : R) (M : Matrix (Fin q) (Fin q) (CoefficientArray m R)) (r l : Fin q) :
    CoefficientArray m R := M.adjugate r l * arrayReciprocal v M.det

theorem matrixReciprocal_mul {q : ℕ} (v : R) (M : Matrix (Fin q) (Fin q) (CoefficientArray m R)) (r l : Fin q) :
    ∑ s, matrixReciprocal v M r s * M s l = if r = l then M.det * arrayReciprocal v M.det else 0 := by
  have h := congrFun (congrFun (Matrix.adjugate_mul M) r) l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  calc ∑ s, matrixReciprocal v M r s * M s l = (∑ s, M.adjugate r s * M s l) * arrayReciprocal v M.det := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by rw [matrixReciprocal]; ring
    _ = _ := by
        rw [h]
        split_ifs <;> simp

theorem mul_matrixReciprocal {q : ℕ} (v : R) (M : Matrix (Fin q) (Fin q) (CoefficientArray m R)) (r l : Fin q) :
    ∑ s, M r s * matrixReciprocal v M s l = if r = l then M.det * arrayReciprocal v M.det else 0 := by
  have h := congrFun (congrFun (Matrix.mul_adjugate M) r) l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at h
  calc ∑ s, M r s * matrixReciprocal v M s l = (∑ s, M r s * M.adjugate s l) * arrayReciprocal v M.det := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ => by rw [matrixReciprocal]; ring
    _ = _ := by
        rw [h]
        split_ifs <;> simp

/-! ### The rules of a regular equation -/

namespace ArrayRules

variable {q : ℕ} (ρ : ArrayRules m q R)

/-- The linear part of the equations at the node `j`. Source: `04-calculus.tex:968–977,1018–1031`. -/
def linearPart (j : Fin m) : Matrix (Fin q) (Fin q) (CoefficientArray m R) :=
  fun r l => ρ.D l (headSlice j 0 (ρ.equation r))

/-- The rules with the inverses of the linear parts made from one reciprocal of the ordinary Jacobian.
Source: `04-calculus.tex:968–977,1018–1049`. -/
def solve (v : R) : ArrayRules m q R := { ρ with inverse := fun j => matrixReciprocal v (ρ.linearPart j) }

theorem solve_D (v : R) : (ρ.solve v).D = ρ.D := rfl

variable {ρ}

theorem headSlice_nonneg {j : Fin m} {X : CoefficientArray m R} (hX : Nonneg X) : Nonneg (headSlice j 0 X) := by
  classical
  intro ν hν
  rw [headSlice_apply, unit_zero, add_zero] at hν
  split_ifs at hν
  · exact hX ν hν
  · exact (hν rfl).elim

theorem headSlice_leading (j : Fin m) (X : CoefficientArray m R) : (headSlice j 0 X).coeff 0 = X.coeff 0 := by
  classical
  rw [headSlice_apply, ite_eq_left (cut_zero _), unit_zero, add_zero]

/-- The Euler terms of a nonnegative array are positive. -/
theorem euler_pos {j : Fin m} {X Y : CoefficientArray m R} (hX : Nonneg X) (hY : Y ∈ supportSubring R (firstExponents j))
    (s : ℂ →+* R) (ν : FlagExponent m) (hν : (weightArray s j X * Y).coeff ν ≠ 0) : 0 < ν := by
  obtain ⟨α, β, e, hα, hβ⟩ := coeff_mul_ne hν
  change s (exponentCoordinates m α j) * X.coeff α ≠ 0 at hα
  have nz : exponentCoordinates m α j ≠ 0 := fun h => left_ne_zero_of_mul hα (by rw [h, Complex.ofReal_zero, _root_.map_zero])
  have pos : 0 < α := lt_of_le_of_ne (hX α (right_ne_zero_of_mul hα)) fun h => nz (by rw [← h, coordinates_zero])
  obtain ⟨l, before, lt⟩ := first_difference pos
  obtain ⟨zero, nonneg⟩ := hY β hβ
  have earlier (i : Fin m) (hi : i.val < j.val) : exponentCoordinates m β i = 0 := by
    have := congrArg (fun μ => exponentCoordinates m μ i) zero
    simpa only [cut_coordinates, ite_eq_left hi, coordinates_zero] using this
  have le : l ≤ j := by
    by_contra gt
    exact nz (by rw [← before j (not_le.mp gt), coordinates_zero])
  rw [← e]
  refine lt_of_first_difference l (fun i hi => ?_) ?_
  · rw [coordinates_add, ← before i hi, coordinates_zero, earlier i (lt_of_lt_of_le hi le), add_zero]
  · rw [coordinates_zero] at lt ⊢
    rw [coordinates_add]
    rcases le.lt_or_eq with h | h
    · rw [earlier l h, add_zero]
      exact lt
    · rw [h] at lt ⊢
      exact add_pos_of_pos_of_nonneg lt nonneg

theorem D_nonneg (first : ∀ j i, ρ.symbol j i ∈ supportSubring R (firstExponents j)) (i : Fin q)
    {X : CoefficientArray m R} (hX : Nonneg X) : Nonneg (ρ.D i X) := by
  refine (supportSubring R _).add_mem (fun ν hν => hX ν fun z => hν ?_)
    ((supportSubring R _).sum_mem fun j _ ν hν => (euler_pos hX (first j i) ρ.scalar ν hν).le)
  change ρ.deriv i (X.coeff ν) = 0
  rw [z, ρ.deriv_zero]

theorem D_leading (first : ∀ j i, ρ.symbol j i ∈ supportSubring R (firstExponents j)) (i : Fin q)
    {X : CoefficientArray m R} (hX : Nonneg X) : (ρ.D i X).coeff 0 = ρ.deriv i (X.coeff 0) := by
  rw [D, CoefficientArray.coeff_add, Pi.add_apply, coeff_sum, Finset.sum_eq_zero fun j _ => ?_, add_zero]
  · rfl
  · by_contra nz
    exact lt_irrefl _ (euler_pos hX (first j i) ρ.scalar 0 nz)

/-- The leading determinant of the linear parts is the same at every node. -/
theorem linearPart_leading (first : ∀ j i, ρ.symbol j i ∈ supportSubring R (firstExponents j))
    (positive : ∀ r, Nonneg (ρ.equation r)) (j : Fin m) : (ρ.linearPart j).det.coeff 0 =
      Matrix.det fun r l => ρ.deriv l ((ρ.equation r).coeff 0) := by
  refine (det_leading fun r l => D_nonneg first l (headSlice_nonneg (positive r))).trans
    (congrArg Matrix.det (funext fun r => funext fun l => ?_))
  change (ρ.D l (headSlice j 0 (ρ.equation r))).coeff 0 = _
  rw [D_leading first l (headSlice_nonneg (positive r)), headSlice_leading]

theorem linearPart_nonneg (first : ∀ j i, ρ.symbol j i ∈ supportSubring R (firstExponents j))
    (positive : ∀ r, Nonneg (ρ.equation r)) (j : Fin m) (r l : Fin q) : Nonneg (ρ.linearPart j r l) :=
  D_nonneg first l (headSlice_nonneg (positive r))

end ArrayRules

#print axioms matrixReciprocal_mul
#print axioms ArrayRules.linearPart_leading

end Hilbert16.CleanRoom.Series
