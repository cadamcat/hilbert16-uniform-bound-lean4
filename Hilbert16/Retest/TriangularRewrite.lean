import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Positive triangular exponent rewrites

A positive triangular change rescales the next exponent by a positive
real number and adds an additive function of it to the remaining exponents.
Such changes preserve lexicographic order and every successive-prefix
support condition. Coefficient reindexing is an injective ring map.
Combining it with a fixed translation gives exact affine extraction.
-/

noncomputable section

namespace Hilbert16.Retest

open scoped Pointwise

universe u

/-- Recursive positive triangular additive changes of exponent coordinates.
The shear into the tail is unrestricted once the head has been fixed. -/
inductive TriangularExponentChange : ℕ → Type
  | empty : TriangularExponentChange 0
  | step {n : ℕ} (scale : ℝ) (positive : 0 < scale)
      (shear : ℝ →+ FlagExponent n) (tail : TriangularExponentChange n) :
      TriangularExponentChange (n + 1)

namespace TriangularExponentChange

variable {n : ℕ}

/-- The explicit triangular map and inverse are additive equivalences. -/
def addEquiv : {n : ℕ} → TriangularExponentChange n →
    FlagExponent n ≃+ FlagExponent n
  | 0, .empty => AddEquiv.refl _
  | _ + 1, .step a ha L e =>
    let E := e.addEquiv
    { toFun := fun v => toLex (a * (ofLex v).1, L (ofLex v).1 + E (ofLex v).2)
      invFun := fun v => toLex ((ofLex v).1 / a,
        E.symm ((ofLex v).2 - L ((ofLex v).1 / a)))
      left_inv := by
        intro v
        have hx : a * (ofLex v).1 / a = (ofLex v).1 :=
          (div_eq_iff ha.ne').mpr (mul_comm _ _)
        change toLex (a * (ofLex v).1 / a,
          E.symm (L (ofLex v).1 + E (ofLex v).2 - L (a * (ofLex v).1 / a))) = v
        simp only [hx, add_sub_cancel_left, E.symm_apply_apply]
        rfl
      right_inv := by
        intro v
        have hx : a * ((ofLex v).1 / a) = (ofLex v).1 := by
          rw [mul_comm, div_mul_cancel₀ _ ha.ne']
        change toLex (a * ((ofLex v).1 / a),
          L ((ofLex v).1 / a) + E (E.symm ((ofLex v).2 - L ((ofLex v).1 / a)))) = v
        simp only [hx, E.apply_symm_apply]
        rw [add_comm (L ((ofLex v).1 / a)) _, sub_add_cancel]
        rfl
      map_add' := by
        intro v w
        change toLex (a * ((ofLex v).1 + (ofLex w).1),
          L ((ofLex v).1 + (ofLex w).1) + E ((ofLex v).2 + (ofLex w).2)) =
          toLex (a * (ofLex v).1 + a * (ofLex w).1,
            (L (ofLex v).1 + E (ofLex v).2) + (L (ofLex w).1 + E (ofLex w).2))
        simp only [mul_add, map_add]
        apply congrArg toLex
        exact Prod.ext rfl (add_add_add_comm _ _ _ _) }

/-- The head scaling and tail shear are the actual coordinate formula. -/
@[simp]
theorem addEquiv_step (a : ℝ) (ha : 0 < a) (L : ℝ →+ FlagExponent n)
    (e : TriangularExponentChange n) (v : FlagExponent (n + 1)) :
    (step a ha L e).addEquiv v =
      toLex (a * (ofLex v).1, L (ofLex v).1 + e.addEquiv (ofLex v).2) := rfl

/-- Positive diagonal factors retain the lexicographic comparison, including
when the first differing coordinate lies arbitrarily deep in the tail. -/
theorem strictMono (e : TriangularExponentChange n) : StrictMono e.addEquiv := by
  induction e with
  | empty => exact fun _ _ h => h
  | @step n a ha L e ih =>
    intro v w hvw
    apply Prod.Lex.lt_iff.mpr
    change a * (ofLex v).1 < a * (ofLex w).1 ∨
      (a * (ofLex v).1 = a * (ofLex w).1 ∧
        L (ofLex v).1 + e.addEquiv (ofLex v).2 <
          L (ofLex w).1 + e.addEquiv (ofLex w).2)
    rcases Prod.Lex.lt_iff.mp hvw with hhead | ⟨hhead, htail⟩
    · exact Or.inl (mul_lt_mul_of_pos_left hhead ha)
    · refine Or.inr ⟨congrArg (fun x => a * x) hhead, ?_⟩
      rw [hhead]
      simpa only [add_comm] using add_lt_add_left (ih htail) (L (ofLex w).1)

/-- The constructed exponent map is an order embedding. -/
def orderEmbedding (e : TriangularExponentChange n) : FlagExponent n ↪o FlagExponent n :=
  OrderEmbedding.ofStrictMono e.addEquiv e.strictMono

/-- Strict-positive increment exponents remain strict positive. -/
theorem positive (e : TriangularExponentChange n) {g : FlagExponent n} (hg : 0 < g) :
    0 < e.addEquiv g := by
  simpa only [map_zero] using e.strictMono hg

/-- The actual image support is prefix left finite. At each fixed head,
the additive shear is only a fixed translation of the tail support. -/
theorem prefixLeftFinite (e : TriangularExponentChange n)
    {A : Set (FlagExponent n)} (hA : PrefixLeftFinite A) :
    PrefixLeftFinite (e.addEquiv '' A) := by
  induction e with
  | empty => trivial
  | @step n a ha L e ih =>
    constructor
    · intro M
      refine ((hA.1 (M / a)).image (fun x => a * x)).subset ?_
      rintro b ⟨⟨v, ⟨w, hw, rfl⟩, rfl⟩, hb⟩
      refine ⟨(ofLex w).1, ⟨⟨w, hw, rfl⟩, ?_⟩, rfl⟩
      apply (le_div_iff₀ ha).mpr
      change (ofLex w).1 * a ≤ M
      change a * (ofLex w).1 ≤ M at hb
      simpa only [mul_comm] using hb
    · intro b
      have ht : PrefixLeftFinite
          (({L (b / a)} : Set (FlagExponent n)) + e.addEquiv '' tailSupport A (b / a)) :=
        (PrefixLeftFinite.of_finite (Set.finite_singleton _)).add (ih (hA.2 (b / a)))
      apply ht.mono
      rintro v ⟨w, hw, hmap⟩
      have hhead : a * (ofLex w).1 = b :=
        congrArg (fun z : FlagExponent (n + 1) => (ofLex z).1) hmap
      have hfirst : (ofLex w).1 = b / a :=
        (eq_div_iff ha.ne').mpr (by simpa only [mul_comm] using hhead)
      have htail : L (ofLex w).1 + e.addEquiv (ofLex w).2 = v :=
        congrArg (fun z : FlagExponent (n + 1) => (ofLex z).2) hmap
      refine ⟨L (b / a), rfl, e.addEquiv (ofLex w).2, ?_, ?_⟩
      · refine ⟨(ofLex w).2, ?_, rfl⟩
        change toLex (b / a, (ofLex w).2) ∈ A
        rw [← hfirst]
        exact hw
      · simpa only [hfirst] using htail

/-- The same concrete map acts on formal series by finite-convolution
algebra. Its support theorem above retains the stronger prefix condition. -/
def seriesRingHom {R : Type u} [Ring R] (e : TriangularExponentChange n) :
    HahnSeries (FlagExponent n) R →+* HahnSeries (FlagExponent n) R :=
  HahnSeries.embDomainRingHom e.addEquiv.toAddMonoidHom e.addEquiv.injective
    (fun _ _ => e.orderEmbedding.le_iff_le)

end TriangularExponentChange

namespace CoefficientArray

variable {n : ℕ} {R : Type u}

/-- Reindex the actual coefficient function by the explicit inverse map. -/
def reindex [Zero R] (a : CoefficientArray n R) (e : TriangularExponentChange n) :
    CoefficientArray n R where
  coeff g := a.coeff (e.addEquiv.symm g)
  prefixLeftFinite := (e.prefixLeftFinite a.prefixLeftFinite).mono (by
    intro g hg
    exact ⟨e.addEquiv.symm g, hg, e.addEquiv.apply_symm_apply g⟩)

@[simp]
theorem coeff_reindex [Zero R] (a : CoefficientArray n R) (e : TriangularExponentChange n)
    (g : FlagExponent n) : (a.reindex e).coeff g = a.coeff (e.addEquiv.symm g) := rfl

/-- Every old leaf is retained at exactly its rewritten exponent. -/
@[simp]
theorem coeff_reindex_map [Zero R] (a : CoefficientArray n R)
    (e : TriangularExponentChange n) (g : FlagExponent n) :
    (a.reindex e).coeff (e.addEquiv g) = a.coeff g := by
  simp only [coeff_reindex, e.addEquiv.symm_apply_apply]

/-- Reindexing carries the entire actual support to its exact image. -/
theorem support_reindex [Zero R] (a : CoefficientArray n R)
    (e : TriangularExponentChange n) :
    Function.support (a.reindex e).coeff = e.addEquiv '' Function.support a.coeff := by
  ext g
  constructor
  · intro hg
    exact ⟨e.addEquiv.symm g, hg, e.addEquiv.apply_symm_apply g⟩
  · rintro ⟨h, hh, rfl⟩
    simpa only [Function.mem_support, coeff_reindex_map] using hh

/-- Reindexing one leaf moves its exponent and keeps its coefficient. -/
theorem reindex_single [Zero R] (e : TriangularExponentChange n) (g : FlagExponent n) (r : R) :
    (single g r).reindex e = single (e.addEquiv g) r := by
  classical
  apply ext
  funext h
  obtain ⟨k, rfl⟩ := e.addEquiv.surjective h
  simp only [coeff_reindex_map, coeff_single, e.addEquiv.injective.eq_iff]

variable [Ring R]

/-- The explicitly defined coefficient pullback agrees with the existing
formal series embedding on every coefficient. -/
theorem toHahnSeries_reindex (a : CoefficientArray n R) (e : TriangularExponentChange n) :
    (a.reindex e).toHahnSeries = e.seriesRingHom a.toHahnSeries := by
  apply HahnSeries.ext
  funext g
  change a.coeff (e.addEquiv.symm g) = (e.seriesRingHom a.toHahnSeries).coeff g
  have hc : (e.seriesRingHom a.toHahnSeries).coeff (e.addEquiv (e.addEquiv.symm g)) =
      a.coeff (e.addEquiv.symm g) := HahnSeries.embDomain_coeff
  simpa only [e.addEquiv.apply_symm_apply] using hc.symm

end CoefficientArray

namespace TriangularExponentChange

variable {n : ℕ} {R : Type u} [Ring R]

/-- Exact triangular coefficient reindexing preserves finite algebra. -/
def arrayRingHom (e : TriangularExponentChange n) :
    CoefficientArray n R →+* CoefficientArray n R where
  toFun a := a.reindex e
  map_zero' := by
    apply CoefficientArray.toHahnSeries_injective
    simp only [CoefficientArray.toHahnSeries_reindex, CoefficientArray.toHahnSeries_zero, map_zero]
  map_one' := by
    apply CoefficientArray.toHahnSeries_injective
    simp only [CoefficientArray.toHahnSeries_reindex, CoefficientArray.toHahnSeries_one, map_one]
  map_add' a b := by
    apply CoefficientArray.toHahnSeries_injective
    simp only [CoefficientArray.toHahnSeries_reindex, CoefficientArray.toHahnSeries_add, map_add]
  map_mul' a b := by
    apply CoefficientArray.toHahnSeries_injective
    simp only [CoefficientArray.toHahnSeries_reindex, CoefficientArray.toHahnSeries_mul, map_mul]

/-- No coefficient identity is lost under a triangular rewrite. -/
theorem arrayRingHom_injective (e : TriangularExponentChange n) :
    Function.Injective (e.arrayRingHom : CoefficientArray n R → CoefficientArray n R) := by
  intro a b hab
  apply CoefficientArray.ext
  funext g
  have hg := congrArg (fun v : CoefficientArray n R => v.coeff (e.addEquiv g)) hab
  change (a.reindex e).coeff (e.addEquiv g) = (b.reindex e).coeff (e.addEquiv g) at hg
  simpa only [CoefficientArray.coeff_reindex_map] using hg

end TriangularExponentChange

namespace CoefficientArray

variable {n : ℕ} {R : Type u} [Ring R]

/-- A rewritten fixed monomial retains coefficient one. -/
theorem reindex_monomial (e : TriangularExponentChange n) (g : FlagExponent n) :
    (monomial g : CoefficientArray n R).reindex e = monomial (e.addEquiv g) :=
  reindex_single e g 1

/-- Fixed exponent translation is rewritten by the same additive map. -/
theorem reindex_shift (a : CoefficientArray n R) (e : TriangularExponentChange n)
    (g : FlagExponent n) :
    (shift g a).reindex e = shift (e.addEquiv g) (a.reindex e) := by
  change e.arrayRingHom (monomial g * a) = _
  rw [map_mul]
  change (monomial g : CoefficientArray n R).reindex e * a.reindex e = _
  rw [reindex_monomial]
  rfl

/-- An affine rewrite applies the triangular change followed by the exact
fixed monomial translation. -/
def affineReindex (a : CoefficientArray n R) (e : TriangularExponentChange n)
    (b : FlagExponent n) : CoefficientArray n R := shift b (a.reindex e)

@[simp]
theorem coeff_affineReindex (a : CoefficientArray n R) (e : TriangularExponentChange n)
    (b g : FlagExponent n) :
    (a.affineReindex e b).coeff g = a.coeff (e.addEquiv.symm (g - b)) := by
  rw [affineReindex, coeff_shift, coeff_reindex]

/-- Exact affine reindexing retains every old germ, including at negative
raw exponents and negative translations. -/
theorem coeff_affineReindex_map (a : CoefficientArray n R) (e : TriangularExponentChange n)
    (b g : FlagExponent n) :
    (a.affineReindex e b).coeff (b + e.addEquiv g) = a.coeff g := by
  rw [coeff_affineReindex, add_sub_cancel_left, e.addEquiv.symm_apply_apply]

/-- The actual affine support is its exact image, not a selected bound. -/
theorem support_affineReindex (a : CoefficientArray n R) (e : TriangularExponentChange n)
    (b : FlagExponent n) :
    Function.support (a.affineReindex e b).coeff =
      (fun g => b + e.addEquiv g) '' Function.support a.coeff := by
  rw [affineReindex, support_shift, support_reindex, Set.image_image]

/-- A fixed affine rewrite preserves coefficient addition and zero. -/
def affineReindexHom (e : TriangularExponentChange n) (b : FlagExponent n) :
    CoefficientArray n R →+ CoefficientArray n R where
  toFun a := a.affineReindex e b
  map_zero' := by
    change shift b (e.arrayRingHom 0) = 0
    rw [map_zero, shift_zero_array]
  map_add' a d := by
    change shift b (e.arrayRingHom (a + d)) = _
    rw [map_add, shift_add]
    rfl

/-- Affine extraction cannot identify different source arrays. -/
theorem affineReindexHom_injective (e : TriangularExponentChange n) (b : FlagExponent n) :
    Function.Injective (affineReindexHom e b : CoefficientArray n R → CoefficientArray n R) := by
  intro a d had
  apply ext
  funext g
  have hg := congrArg (fun v : CoefficientArray n R => v.coeff (b + e.addEquiv g)) had
  change (a.affineReindex e b).coeff (b + e.addEquiv g) =
    (d.affineReindex e b).coeff (b + e.addEquiv g) at hg
  simpa only [coeff_affineReindex_map] using hg

end CoefficientArray

#print axioms TriangularExponentChange.addEquiv
#print axioms TriangularExponentChange.strictMono
#print axioms TriangularExponentChange.positive
#print axioms TriangularExponentChange.prefixLeftFinite
#print axioms CoefficientArray.support_reindex
#print axioms CoefficientArray.reindex_single
#print axioms TriangularExponentChange.arrayRingHom
#print axioms TriangularExponentChange.arrayRingHom_injective
#print axioms CoefficientArray.reindex_shift
#print axioms CoefficientArray.support_affineReindex
#print axioms CoefficientArray.affineReindexHom
#print axioms CoefficientArray.affineReindexHom_injective

end Hilbert16.Retest
