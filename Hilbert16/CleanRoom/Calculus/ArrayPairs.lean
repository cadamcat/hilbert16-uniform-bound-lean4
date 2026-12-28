import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Relations between coefficients pass to the solved recursion

Two rings of coefficients are related by a subring of their product. When the relation holds for the scalars, the
derivations, the symbols, the equations and the reciprocals of the Jacobians, it holds for all coefficients of the
solved recursions, also through the inverses, whose coefficients are finite sums of products.
Source: `04-calculus.tex:356–402,1018–1049,1086–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m q : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

theorem pair_sub {B B' : Type*} [CommRing B] [CommRing B'] (E : Subring (B × B')) {a c : B} {a' c' : B'} (h : (a, a') ∈ E)
    (k : (c, c') ∈ E) : (a - c, a' - c') ∈ E := E.sub_mem h k

/-- The pairs of arrays with related coefficients. -/
def pairArrays (m : ℕ) (T : Subring (R × R')) : Subring (CoefficientArray m R × CoefficientArray m R') where
  carrier := {X | ∀ ν, (X.1.coeff ν, X.2.coeff ν) ∈ T}
  zero_mem' _ := T.zero_mem
  one_mem' ν := by
    change ((1 : CoefficientArray m R).coeff ν, (1 : CoefficientArray m R').coeff ν) ∈ T
    rw [CoefficientArray.coeff_one, CoefficientArray.coeff_one]
    split_ifs
    · exact T.one_mem
    · exact T.zero_mem
  add_mem' h k ν := T.add_mem (h ν) (k ν)
  neg_mem' h ν := T.neg_mem (h ν)
  mul_mem' {X Y} hX hY ν := by
    classical
    let D := Finset.antidiagonal X.1.toHahnSeries.isPWO_support Y.1.toHahnSeries.isPWO_support ν ∪
      Finset.antidiagonal X.2.toHahnSeries.isPWO_support Y.2.toHahnSeries.isPWO_support ν
    have sum (p : FlagExponent m × FlagExponent m) (hp : p ∈ D) : p.1 + p.2 = ν := by
      rcases Finset.mem_union.mp hp with h | h
      · exact (Finset.mem_antidiagonal.mp h).2.2
      · exact (Finset.mem_antidiagonal.mp h).2.2
    change ((X.1 * Y.1).coeff ν, (X.2 * Y.2).coeff ν) ∈ T
    rw [coeff_mul_on X.1 Y.1 ν D sum fun α β e hα hβ =>
        Finset.mem_union_left _ (Finset.mem_antidiagonal.mpr ⟨hα, hβ, e⟩),
      coeff_mul_on X.2 Y.2 ν D sum fun α β e hα hβ =>
        Finset.mem_union_right _ (Finset.mem_antidiagonal.mpr ⟨hα, hβ, e⟩)]
    exact pair_sum T D fun p _ => pair_mul T (hX p.1) (hY p.2)

theorem mem_pairArrays {T : Subring (R × R')} {X : CoefficientArray m R} {X' : CoefficientArray m R'} :
    (X, X') ∈ pairArrays m T ↔ ∀ ν, (X.coeff ν, X'.coeff ν) ∈ T := Iff.rfl

theorem pair_constant {T : Subring (R × R')} {c : R} {c' : R'} (h : (c, c') ∈ T) :
    (CoefficientArray.constantHom m R c, CoefficientArray.constantHom m R' c') ∈ pairArrays m T := fun ν => by
  classical
  change ((CoefficientArray.constantHom m R c).coeff ν, (CoefficientArray.constantHom m R' c').coeff ν) ∈ T
  rw [CoefficientArray.coeff_constantHom, CoefficientArray.coeff_constantHom]
  split_ifs
  · exact h
  · exact T.zero_mem

theorem powers_coeff_on {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] (x : HahnSeries Γ R)
    (hx : 0 < x.orderTop) (g : Γ) : ∃ N : Finset ℕ, ∀ N', N ⊆ N' →
      (HahnSeries.SummableFamily.powers x).hsum.coeff g = ∑ n ∈ N', (x ^ n).coeff g := by
  refine ⟨((HahnSeries.SummableFamily.powers x).finite_co_support g).toFinset, fun N' h => ?_⟩
  rw [HahnSeries.SummableFamily.coeff_hsum_eq_sum_of_subset (t := N') fun n hn => h ((Set.Finite.mem_toFinset _).mpr hn)]
  exact Finset.sum_congr rfl fun n _ => by rw [HahnSeries.SummableFamily.powers_of_orderTop_pos hx]

theorem geometric_coeff_on (f : CoefficientArray m R) (h : ∀ ν, f.coeff ν ≠ 0 → 0 < ν) (ν : FlagExponent m) :
    ∃ N : Finset ℕ, ∀ N', N ⊆ N' → (geometric f h).coeff ν = ∑ n ∈ N', (f ^ n).coeff ν := by
  obtain ⟨N, eq⟩ := powers_coeff_on f.toHahnSeries (orderTop_pos h) ν
  refine ⟨N, fun N' sub => (eq N' sub).trans (Finset.sum_congr rfl fun n _ => ?_)⟩
  rw [← pow_series]
  rfl

theorem pair_geometric {T : Subring (R × R')} {f : CoefficientArray m R} {f' : CoefficientArray m R'}
    (h : ∀ ν, f.coeff ν ≠ 0 → 0 < ν) (h' : ∀ ν, f'.coeff ν ≠ 0 → 0 < ν) (hf : (f, f') ∈ pairArrays m T) :
    (geometric f h, geometric f' h') ∈ pairArrays m T := fun ν => by
  classical
  obtain ⟨N, e⟩ := geometric_coeff_on f h ν
  obtain ⟨N', e'⟩ := geometric_coeff_on f' h' ν
  change ((geometric f h).coeff ν, (geometric f' h').coeff ν) ∈ T
  rw [e _ Finset.subset_union_left, e' _ (Finset.subset_union_right (s₁ := N))]
  exact pair_sum T _ fun n _ => (pairArrays m T).pow_mem hf n ν

theorem pair_arrayReciprocal {T : Subring (R × R')} {v : R} {v' : R'} (hv : (v, v') ∈ T) {d : CoefficientArray m R}
    {d' : CoefficientArray m R'} (pos : Nonneg d) (pos' : Nonneg d') (hd : (d, d') ∈ pairArrays m T) :
    (arrayReciprocal v d, arrayReciprocal v' d') ∈ pairArrays m T := by
  rw [arrayReciprocal_of pos, arrayReciprocal_of pos']
  have c := pair_constant (m := m) hv
  refine pair_mul _ c (pair_geometric _ _ (pair_mul _ c ?_))
  exact (pairArrays m T).sub_mem (pair_constant (hd 0)) hd

section Matrices

variable {B B' : Type*} [CommRing B] [CommRing B'] (T : Subring (B × B'))

theorem pair_det {M : Matrix (Fin q) (Fin q) B}
    {M' : Matrix (Fin q) (Fin q) B'} (h : ∀ r l, (M r l, M' r l) ∈ T) : (M.det, M'.det) ∈ T := by
  have key := det_mem T (M := Matrix.of fun r l => (M r l, M' r l)) h
  have e1 := (RingHom.fst B B').map_det (Matrix.of fun r l => (M r l, M' r l))
  have e2 := (RingHom.snd B B').map_det (Matrix.of fun r l => (M r l, M' r l))
  rwa [show (Matrix.of fun r l => (M r l, M' r l)).det = (M.det, M'.det) from Prod.ext e1 e2] at key

theorem pair_adjugate {M : Matrix (Fin q) (Fin q) B}
    {M' : Matrix (Fin q) (Fin q) B'} (h : ∀ r l, (M r l, M' r l) ∈ T) (r l : Fin q) :
    (M.adjugate r l, M'.adjugate r l) ∈ T := by
  have key := adjugate_mem T (M := Matrix.of fun r l => (M r l, M' r l)) h r l
  have e1 := congrFun (congrFun ((RingHom.fst B B').map_adjugate (Matrix.of fun r l => (M r l, M' r l))) r) l
  have e2 := congrFun (congrFun ((RingHom.snd B B').map_adjugate (Matrix.of fun r l => (M r l, M' r l))) r) l
  rwa [show (Matrix.of fun r l => (M r l, M' r l)).adjugate r l = (M.adjugate r l, M'.adjugate r l) from
    Prod.ext e1 e2] at key

end Matrices

/-- Two solved rules with related data keep the related coefficients.
Source: `04-calculus.tex:356–402,1018–1049`. -/
theorem kept_coefficients {ρ : ArrayRules m q R} {ρ' : ArrayRules m q R'} (T : Subring (R × R')) (seeds : ρ.seeds = ρ'.seeds)
    (scalar : ∀ c, (ρ.scalar c, ρ'.scalar c) ∈ T) (deriv : ∀ i x x', (x, x') ∈ T → (ρ.deriv i x, ρ'.deriv i x') ∈ T)
    (symbol : ∀ j i, (ρ.symbol j i, ρ'.symbol j i) ∈ pairArrays m T)
    (equation : ∀ r, (ρ.equation r, ρ'.equation r) ∈ pairArrays m T)
    (first : ∀ j i, ρ.symbol j i ∈ supportSubring R (firstExponents j))
    (first' : ∀ j i, ρ'.symbol j i ∈ supportSubring R' (firstExponents j))
    (positive : ∀ r, Nonneg (ρ.equation r)) (positive' : ∀ r, Nonneg (ρ'.equation r))
    {v : R} {v' : R'} (hv : (v, v') ∈ T) (p : ℕ) : Kept (ρ.solve v) (ρ'.solve v') p (pairArrays m T) := by
  have D (i : Fin q) (X : CoefficientArray m R) (X' : CoefficientArray m R') (h : (X, X') ∈ pairArrays m T) :
      (ρ.D i X, ρ'.D i X') ∈ pairArrays m T :=
    pair_add _ (fun ν => deriv i _ _ (h ν)) (pair_sum _ _ fun j _ => pair_mul _ (fun ν => pair_mul T (scalar _) (h ν)) (symbol j i))
  have slice (j : Fin m) (a : ℝ) (X : CoefficientArray m R) (X' : CoefficientArray m R') (h : (X, X') ∈ pairArrays m T) :
      (headSlice j a X, headSlice j a X') ∈ pairArrays m T := fun ν => by
    classical
    change ((headSlice j a X).coeff ν, (headSlice j a X').coeff ν) ∈ T
    rw [headSlice_apply, headSlice_apply]
    split_ifs
    · exact h _
    · exact T.zero_mem
  have linear (j : Fin m) (r l : Fin q) : (ρ.linearPart j r l, ρ'.linearPart j r l) ∈ pairArrays m T :=
    D l _ _ (slice j 0 _ _ (equation r))
  exact
    { seeds := seeds
      const := fun c => pair_constant (scalar c)
      deriv := D
      slice := fun j a X X' _ h => slice j a X X' h
      equation := equation
      inverse := fun j r l _ => pair_mul _ (pair_adjugate _ (linear j) r l) (pair_arrayReciprocal hv
        (det_mem _ (ArrayRules.linearPart_nonneg first positive j)) (det_mem _ (ArrayRules.linearPart_nonneg first' positive' j))
        (pair_det _ (linear j))) }

#print axioms kept_coefficients

end Hilbert16.CleanRoom.Series
