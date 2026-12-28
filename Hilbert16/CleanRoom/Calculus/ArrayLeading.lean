import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.ArrayRules
import Hilbert16.CleanRoom.Calculus.ScaleSeries
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TaylorGerm
/-! # Maps of coefficients and the leading coefficient of one step

A ring homomorphism acts on arrays through their coefficients and commutes with the weights and the slices. On arrays
of the depth after a node, the slices at that node are constant, so the leading coefficient of one step of the
re-expansion is the finite collision sum of the leading coefficients.
Source: `04-calculus.tex:1018–1049,1086–1105`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m : ℕ} {R R' : Type*} [CommRing R] [CommRing R']

/-! ### Maps of coefficients -/

/-- A ring homomorphism on the coefficients of arrays. -/
def arrayMap (m : ℕ) (f : R →+* R') : CoefficientArray m R →+* CoefficientArray m R' where
  toFun X := mapArray f f.map_zero X
  map_one' := by
    refine CoefficientArray.ext (funext fun ν => ?_)
    change f ((1 : CoefficientArray m R).coeff ν) = _
    rw [CoefficientArray.coeff_one, CoefficientArray.coeff_one]
    split_ifs
    · exact f.map_one
    · exact f.map_zero
  map_zero' := CoefficientArray.ext (funext fun ν => f.map_zero)
  map_add' X Y := CoefficientArray.ext (funext fun ν => f.map_add _ _)
  map_mul' X Y := by
    refine CoefficientArray.ext (funext fun ν => ?_)
    change f ((X * Y).coeff ν) = _
    have h := coeff_mul_on (mapArray f f.map_zero X) (mapArray f f.map_zero Y) ν
      (Finset.antidiagonal X.toHahnSeries.isPWO_support Y.toHahnSeries.isPWO_support ν)
      (fun p hp => (Finset.mem_antidiagonal.mp hp).2.2) fun α β e hα hβ =>
        Finset.mem_antidiagonal.mpr ⟨fun z => hα ((congrArg f z).trans f.map_zero), fun z => hβ ((congrArg f z).trans f.map_zero), e⟩
    rw [h, CoefficientArray.coeff_mul, map_sum]
    exact Finset.sum_congr rfl fun p _ => f.map_mul _ _

theorem arrayMap_coeff (f : R →+* R') (X : CoefficientArray m R) (ν : FlagExponent m) :
    (arrayMap m f X).coeff ν = f (X.coeff ν) := rfl

theorem arrayMap_const (f : R →+* R') (c : R) :
    arrayMap m f (CoefficientArray.constantHom m R c) = CoefficientArray.constantHom m R' (f c) := by
  rw [← monomial_zero_eq, ← monomial_zero_eq]
  refine CoefficientArray.ext (funext fun ν => ?_)
  rw [arrayMap_coeff]
  by_cases h : ν = 0
  · rw [h, monomial_self, monomial_self]
  · rw [monomial_ne _ h, monomial_ne _ h, f.map_zero]

theorem arrayMap_weight (f : R →+* R') (s : ℂ →+* R) (s' : ℂ →+* R') (hs : ∀ c, f (s c) = s' c) (j : Fin m)
    (X : CoefficientArray m R) : arrayMap m f (weightArray s j X) = weightArray s' j (arrayMap m f X) :=
  CoefficientArray.ext (funext fun ν => by
    change f (s _ * X.coeff ν) = s' _ * f (X.coeff ν)
    rw [f.map_mul, hs])

theorem arrayMap_slice (f : R →+* R') (j : Fin m) (a : ℝ) (X : CoefficientArray m R) :
    arrayMap m f (headSlice j a X) = headSlice j a (arrayMap m f X) := by
  classical
  refine CoefficientArray.ext (funext fun ν => ?_)
  rw [arrayMap_coeff, headSlice_apply, headSlice_apply]
  split_ifs
  · rfl
  · exact f.map_zero

/-! ### The leading coefficient of one step -/

namespace ArrayRules

variable {q : ℕ} (ρ : ArrayRules m q R)

/-- Iterated derivatives of coefficients. -/
def coefficientJet : List (Fin q) → R → R
  | [], x => x
  | i :: w, x => ρ.deriv i (coefficientJet w x)

theorem coefficientJet_zero (w : List (Fin q)) : ρ.coefficientJet w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [coefficientJet, ih, ρ.deriv_zero]

/-- The leading coefficients of the factors of the recursion. Source: `04-calculus.tex:1018–1049`. -/
def leadingAtom (j : Fin m) : OwningTaylorAtom q → R
  | .inverse r l => (ρ.inverse j r l).coeff 0
  | .tensor a h color r => open Classical in if a = 0 ∧ h = 0 then 0 else
      ρ.scalar (1 / (h.factorial : ℂ)) * ρ.coefficientJet (List.ofFn color) ((ρ.equation r).coeff (unit j a))

/-- The leading coefficient of the correction. Source: `04-calculus.tex:1033–1049`. -/
def leadingCorrection (j : Fin m) (g : ℝ) (r : Fin q) : R :=
  MvPolynomial.eval₂ ρ.scalar (ρ.leadingAtom j) (owningCoefficientPolynomial (ρ.seeds j) (owningExponent g) r)

variable {ρ}

theorem jet_nonneg (first : ∀ j i, ρ.symbol j i ∈ supportSubring R (firstExponents j)) {X : CoefficientArray m R}
    (hX : Nonneg X) (w : List (Fin q)) : Nonneg (ρ.jet w X) := by
  induction w with
  | nil => exact hX
  | cons i w ih => exact D_nonneg first i ih

theorem jet_leading (first : ∀ j i, ρ.symbol j i ∈ supportSubring R (firstExponents j)) {X : CoefficientArray m R}
    (hX : Nonneg X) (w : List (Fin q)) : (ρ.jet w X).coeff 0 = ρ.coefficientJet w (X.coeff 0) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [jet, D_leading first i (jet_nonneg first hX w), ih, coefficientJet]

/-- On arrays of the depth after the node the slices at the node are constant. -/
theorem slice_constant {j : Fin m} {X : CoefficientArray m R} (hX : Depth (j.val + 1) X) (a : ℝ) (ν : FlagExponent m)
    (h : (headSlice j a X).coeff ν ≠ 0) : ν = 0 := by
  classical
  rw [headSlice_apply] at h
  split_ifs at h with z
  · have := hX _ h
    rw [cut_add, z, zero_add, cut_unit_lt (Nat.lt_succ_self _)] at this
    exact add_eq_right.mp this.symm
  · exact (h rfl).elim

theorem slice_nonneg {j : Fin m} {X : CoefficientArray m R} (hX : Depth (j.val + 1) X) (a : ℝ) :
    Nonneg (headSlice j a X) := fun ν h => (slice_constant hX a ν h).ge

theorem slice_leading (j : Fin m) (X : CoefficientArray m R) (a : ℝ) : (headSlice j a X).coeff 0 = X.coeff (unit j a) := by
  classical
  rw [headSlice_apply, ite_eq_left (cut_zero _), zero_add]

theorem const_nonneg (c : ℂ) : Nonneg (ρ.const c) := constantHom_mem_support _ _

theorem const_leading (c : ℂ) : (ρ.const c).coeff 0 = ρ.scalar c := by
  rw [const, ← monomial_zero_eq, monomial_self]

section Step

variable (first : ∀ j i, ρ.symbol j i ∈ supportSubring R (firstExponents j)) {j : Fin m}
  (deep : ∀ r, Depth (j.val + 1) (ρ.equation r)) (inverse : ∀ r l, Nonneg (ρ.inverse j r l))
include first deep inverse

theorem atom_nonneg (t : OwningTaylorAtom q) : Nonneg (ρ.atom j t) := by
  cases t with
  | inverse r l => exact inverse r l
  | tensor a h color r =>
    by_cases z : a = 0 ∧ h = 0
    · rw [ρ.atom_constant j z]
      exact (supportSubring R _).zero_mem
    · rw [ρ.atom_tensor j z]
      exact (supportSubring R _).mul_mem (const_nonneg _) (jet_nonneg first (slice_nonneg (deep r) a) _)

theorem atom_leading (t : OwningTaylorAtom q) : (ρ.atom j t).coeff 0 = ρ.leadingAtom j t := by
  cases t with
  | inverse r l => rfl
  | tensor a h color r =>
    by_cases z : a = 0 ∧ h = 0
    · rw [ρ.atom_constant j z]
      exact (ite_eq_left z).symm
    · rw [ρ.atom_tensor j z, const, coeff_const_mul, jet_leading first (slice_nonneg (deep r) a), slice_leading]
      exact (ite_eq_right z).symm

theorem correction_nonneg_leading (g : ℝ) (r : Fin q) :
    Nonneg (ρ.correction j g r) ∧ (ρ.correction j g r).coeff 0 = ρ.leadingCorrection j g r := by
  let N := supportSubring R (nonnegExponents m)
  let s : ℂ →+* N := ((CoefficientArray.constantHom m R).comp ρ.scalar).codRestrict N fun c => constantHom_mem_support _ _
  let t : OwningTaylorAtom q → N := fun t => ⟨ρ.atom j t, atom_nonneg first deep inverse t⟩
  let x : N := MvPolynomial.eval₂ s t (owningCoefficientPolynomial (ρ.seeds j) (owningExponent g) r)
  have e1 : ρ.correction j g r = x.val := (MvPolynomial.hom_eval₂ _ s N.subtype t).symm
  have e2 : x.val.coeff 0 = ρ.leadingCorrection j g r := by
    refine (MvPolynomial.hom_eval₂ _ s (zeroCoefficient m R) t).trans ?_
    unfold leadingCorrection
    congr 1
    · refine RingHom.ext fun c => ?_
      exact const_leading c
    · funext l
      exact atom_leading first deep inverse l
  rw [e1]
  exact ⟨x.property, e2⟩

/-- The leading coefficient of one step. Source: `04-calculus.tex:1086–1093`. -/
theorem step_leading {X : CoefficientArray m R} (hX : Depth (j.val + 1) X) (g : ℝ) : (ρ.step j g X).coeff 0 =
    ∑ c ∈ collisions (heads_finite j X) (ρ.seeds j) g, ScaleRing.collisionWeight
      (fun a h color => ρ.scalar (1 / (h.factorial : ℂ)) * ρ.coefficientJet (List.ofFn color) (X.coeff (unit j a)))
      (ρ.leadingCorrection j) c := by
  rw [step, coeff_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [collision, ScaleRing.collisionWeight, ScaleRing.collisionWeight, coeff_sum]
  refine Finset.sum_congr rfl fun color _ => ?_
  let N := supportSubring R (nonnegExponents m)
  let y : N := ⟨ρ.const (1 / (c.2.length.factorial : ℂ)) * ρ.jet (List.ofFn color) (headSlice j (ofLex c.1).1 X),
    N.mul_mem (const_nonneg _) (jet_nonneg first (slice_nonneg hX _) _)⟩
  let z : Fin c.2.length → N := fun t => ⟨_, (correction_nonneg_leading first deep inverse
    (ScaleRing.head (c.2.get t)) (color t)).1⟩
  have h := (zeroCoefficient m R).map_mul y (∏ t, z t)
  rw [map_prod] at h
  have e : (y * ∏ t, z t).val = y.val * ∏ t, (z t).val := by
    rw [Subring.coe_mul]
    congr 1
    exact map_prod N.subtype z Finset.univ
  change (y * ∏ t, z t).val.coeff 0 = y.val.coeff 0 * ∏ t, (z t).val.coeff 0 at h
  rw [e] at h
  refine h.trans (congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun t _ => ?_))
  · change (ρ.const _ * ρ.jet _ _).coeff 0 = _
    rw [const, coeff_const_mul, jet_leading first (slice_nonneg hX _), slice_leading]
  · exact (correction_nonneg_leading first deep inverse _ _).2

end Step

#print axioms step_leading

end ArrayRules

end Hilbert16.CleanRoom.Series
