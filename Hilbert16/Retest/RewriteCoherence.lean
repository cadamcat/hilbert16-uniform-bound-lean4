import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.TriangularRewrite
/-!
# Coherence of triangular and affine coefficient rewrites

Identity, composition and inversion are constructed as positive triangular
changes. Their coefficient maps obey the corresponding exact laws on full
arrays. Affine rewrites include fixed signed translations and have explicit
additive inverses; triangular changes themselves give ring equivalences.
-/

noncomputable section

namespace Hilbert16.Retest

universe u

namespace TriangularExponentChange

variable {n : ℕ}

/-- Retain every exponent coordinate. -/
def identity : (n : ℕ) → TriangularExponentChange n
  | 0 => .empty
  | n + 1 => .step 1 zero_lt_one 0 (identity n)

@[simp]
theorem addEquiv_identity_apply : (n : ℕ) → (g : FlagExponent n) →
    (identity n).addEquiv g = g
  | 0, _ => rfl
  | n + 1, g => by
    change toLex (1 * (ofLex g).1, 0 + (identity n).addEquiv (ofLex g).2) = g
    rw [one_mul, zero_add, addEquiv_identity_apply]
    rfl

@[simp]
theorem addEquiv_identity (n : ℕ) : (identity n).addEquiv = AddEquiv.refl _ := by
  ext g
  exact addEquiv_identity_apply n g

/-- Compose two triangular changes, first the left one and then the right
one. The new shear includes the second tail's action on the first shear. -/
def trans : {n : ℕ} → TriangularExponentChange n → TriangularExponentChange n →
    TriangularExponentChange n
  | 0, .empty, .empty => .empty
  | _ + 1, .step a ha L e, .step b hb K f =>
    .step (b * a) (mul_pos hb ha)
      { toFun := fun x => K (a * x) + f.addEquiv (L x)
        map_zero' := by simp
        map_add' := by
          intro x y
          simp only [mul_add, map_add]
          exact add_add_add_comm _ _ _ _ }
      (e.trans f)

/-- The constructed composition has exactly the composed exponent formula. -/
@[simp]
theorem addEquiv_trans_apply : {n : ℕ} → (e f : TriangularExponentChange n) →
    (g : FlagExponent n) → (e.trans f).addEquiv g = f.addEquiv (e.addEquiv g)
  | 0, .empty, .empty, _ => rfl
  | _ + 1, .step a ha L e, .step b hb K f, g => by
    change toLex ((b * a) * (ofLex g).1,
      (K (a * (ofLex g).1) + f.addEquiv (L (ofLex g).1)) +
        (e.trans f).addEquiv (ofLex g).2) =
      toLex (b * (a * (ofLex g).1),
        K (a * (ofLex g).1) + f.addEquiv (L (ofLex g).1 + e.addEquiv (ofLex g).2))
    rw [addEquiv_trans_apply e f, map_add, mul_assoc, add_assoc]

theorem addEquiv_trans (e f : TriangularExponentChange n) :
    (e.trans f).addEquiv = e.addEquiv.trans f.addEquiv := by
  ext g
  exact addEquiv_trans_apply e f g

/-- Reverse all diagonal scalings and tail shears within the same class
of positive triangular changes. -/
def inverse : {n : ℕ} → TriangularExponentChange n → TriangularExponentChange n
  | 0, .empty => .empty
  | _ + 1, .step a ha L e =>
    .step a⁻¹ (inv_pos.mpr ha)
      { toFun := fun x => -e.addEquiv.symm (L (x / a))
        map_zero' := by simp
        map_add' := by
          intro x y
          simp only [add_div, map_add, neg_add] }
      e.inverse

/-- The constructed inverse agrees with the actual additive inverse map. -/
@[simp]
theorem addEquiv_inverse_apply : {n : ℕ} → (e : TriangularExponentChange n) →
    (g : FlagExponent n) → e.inverse.addEquiv g = e.addEquiv.symm g
  | 0, .empty, _ => rfl
  | _ + 1, .step a ha L e, g => by
    change toLex (a⁻¹ * (ofLex g).1,
      -e.addEquiv.symm (L ((ofLex g).1 / a)) + e.inverse.addEquiv (ofLex g).2) =
      toLex ((ofLex g).1 / a, e.addEquiv.symm ((ofLex g).2 - L ((ofLex g).1 / a)))
    rw [addEquiv_inverse_apply e, map_sub]
    apply congrArg toLex
    apply Prod.ext
    · rw [div_eq_mul_inv, mul_comm]
    · rw [sub_eq_add_neg, add_comm]

theorem addEquiv_inverse (e : TriangularExponentChange n) :
    e.inverse.addEquiv = e.addEquiv.symm := by
  ext g
  exact addEquiv_inverse_apply e g

/-- Prefix support conditions are also retained in the reverse direction. -/
theorem prefixLeftFinite_inverse (e : TriangularExponentChange n)
    {A : Set (FlagExponent n)} (hA : PrefixLeftFinite A) :
    PrefixLeftFinite (e.addEquiv.symm '' A) := by
  simpa only [addEquiv_inverse] using e.inverse.prefixLeftFinite hA

/-- A triangular rewrite neither creates nor destroys the full prefix
left-finiteness property. -/
theorem prefixLeftFinite_iff (e : TriangularExponentChange n) {A : Set (FlagExponent n)} :
    PrefixLeftFinite (e.addEquiv '' A) ↔ PrefixLeftFinite A := by
  constructor
  · intro hA
    have h := e.prefixLeftFinite_inverse hA
    simpa [Set.image_image] using h
  · exact e.prefixLeftFinite

end TriangularExponentChange

namespace CoefficientArray

variable {n : ℕ} {R : Type u} [Zero R]

/-- Identity exponent rewriting retains every coefficient. -/
@[simp]
theorem reindex_identity (a : CoefficientArray n R) :
    a.reindex (TriangularExponentChange.identity n) = a := by
  apply ext
  funext g
  have hg := coeff_reindex_map a (TriangularExponentChange.identity n) g
  simpa only [TriangularExponentChange.addEquiv_identity_apply] using hg

/-- Successive coefficient reindexings are the coefficient rule for the
constructed composed refinement, on the entire arrays. -/
theorem reindex_trans (a : CoefficientArray n R) (e f : TriangularExponentChange n) :
    (a.reindex e).reindex f = a.reindex (e.trans f) := by
  apply ext
  funext g
  simp only [coeff_reindex, TriangularExponentChange.addEquiv_trans]
  rfl

/-- Reversing a rewrite restores every old coefficient. -/
@[simp]
theorem reindex_inverse (a : CoefficientArray n R) (e : TriangularExponentChange n) :
    (a.reindex e).reindex e.inverse = a := by
  apply ext
  funext g
  simp only [coeff_reindex, TriangularExponentChange.addEquiv_inverse,
    AddEquiv.symm_symm, e.addEquiv.symm_apply_apply]

/-- The reverse change also has the original rewrite as a right inverse. -/
@[simp]
theorem inverse_reindex (a : CoefficientArray n R) (e : TriangularExponentChange n) :
    (a.reindex e.inverse).reindex e = a := by
  apply ext
  funext g
  simp only [coeff_reindex, TriangularExponentChange.addEquiv_inverse,
    AddEquiv.symm_symm, e.addEquiv.apply_symm_apply]

end CoefficientArray

namespace TriangularExponentChange

variable {n : ℕ} {R : Type u} [Ring R]

/-- Triangular coefficient rewriting is an actual ring equivalence, with
the explicitly constructed inverse rewrite as its inverse function. -/
def arrayRingEquiv (e : TriangularExponentChange n) :
    CoefficientArray n R ≃+* CoefficientArray n R where
  toFun a := a.reindex e
  invFun a := a.reindex e.inverse
  left_inv a := a.reindex_inverse e
  right_inv a := a.inverse_reindex e
  map_add' := e.arrayRingHom.map_add
  map_mul' := e.arrayRingHom.map_mul

@[simp]
theorem arrayRingEquiv_apply (e : TriangularExponentChange n) (a : CoefficientArray n R) :
    e.arrayRingEquiv a = a.reindex e := rfl

/-- The inverse equivalence is precisely the inverse coefficient rewrite. -/
@[simp]
theorem arrayRingEquiv_symm_apply (e : TriangularExponentChange n) (a : CoefficientArray n R) :
    e.arrayRingEquiv.symm a = a.reindex e.inverse := rfl

end TriangularExponentChange

namespace CoefficientArray

variable {n : ℕ} {R : Type u} [Ring R]

/-- Affine composition transports the first translation by the second
linear change before adding the second translation. -/
theorem affineReindex_trans (a : CoefficientArray n R) (e f : TriangularExponentChange n)
    (b d : FlagExponent n) :
    (a.affineReindex e b).affineReindex f d =
      a.affineReindex (e.trans f) (d + f.addEquiv b) := by
  simp only [affineReindex, reindex_shift, reindex_trans, shift_shift]

/-- Reverse the triangular change and subtract its inverse image of the
fixed translation to restore every coefficient. -/
@[simp]
theorem affineReindex_inverse (a : CoefficientArray n R) (e : TriangularExponentChange n)
    (b : FlagExponent n) :
    (a.affineReindex e b).affineReindex e.inverse (-e.addEquiv.symm b) = a := by
  simp only [affineReindex, reindex_shift, reindex_inverse,
    TriangularExponentChange.addEquiv_inverse, shift_shift, neg_add_cancel, shift_zero_exponent]

/-- The explicitly reversed affine formula is also a right inverse. -/
@[simp]
theorem inverse_affineReindex (a : CoefficientArray n R) (e : TriangularExponentChange n)
    (b : FlagExponent n) :
    (a.affineReindex e.inverse (-e.addEquiv.symm b)).affineReindex e b = a := by
  simp only [affineReindex, reindex_shift, inverse_reindex, map_neg,
    e.addEquiv.apply_symm_apply, shift_shift, add_neg_cancel, shift_zero_exponent]

/-- Every fixed affine coefficient rewrite has its actual additive
inverse on prefix-left-finite arrays. -/
def affineReindexEquiv (e : TriangularExponentChange n) (b : FlagExponent n) :
    CoefficientArray n R ≃+ CoefficientArray n R where
  toFun a := a.affineReindex e b
  invFun a := a.affineReindex e.inverse (-e.addEquiv.symm b)
  left_inv a := a.affineReindex_inverse e b
  right_inv a := a.inverse_affineReindex e b
  map_add' := (affineReindexHom e b).map_add

end CoefficientArray

#print axioms TriangularExponentChange.identity
#print axioms TriangularExponentChange.addEquiv_trans
#print axioms TriangularExponentChange.addEquiv_inverse
#print axioms TriangularExponentChange.prefixLeftFinite_iff
#print axioms CoefficientArray.reindex_trans
#print axioms CoefficientArray.reindex_inverse
#print axioms CoefficientArray.inverse_reindex
#print axioms TriangularExponentChange.arrayRingEquiv
#print axioms CoefficientArray.affineReindex_trans
#print axioms CoefficientArray.affineReindex_inverse
#print axioms CoefficientArray.inverse_affineReindex
#print axioms CoefficientArray.affineReindexEquiv

end Hilbert16.Retest
