import Hilbert16.CleanRoom.Calculus.ArrayInverse
import Hilbert16.CleanRoom.Calculus.ArrayPrefixes
import Hilbert16.CleanRoom.Calculus.RawRules
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.TaylorGerm
/-! # Simultaneous finite requirements at every earlier prefix

Each depth has its own filter of allowable finite preparations. For a
coefficient, impose one condition from each filter, indexed only by
the exponent up to that depth. In a product only finitely many pairs
of projected exponents have this sum. The same projection through
every power of a positive array suffices for the geometric series.
Source: `03-separation.tex:132–147,1207–1255`,
`04-calculus.tex:245–306,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Filter Set Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m : ℕ} {R : Type*} [CommRing R] {ι : Type*}

/-- Requirements on the earlier exponents. The available inputs at
one depth are allowed to depend on just this part of the exponent. -/
def PrefixControlled (H : ℕ → Filter ι) (D : ι → Subring R) (X : CoefficientArray m R) : Prop :=
  ∃ E : ℕ → FlagExponent m → Set ι, (∀ p γ, E p γ ∈ H p) ∧
    ∀ ν i, (∀ p, i ∈ E p (cut p ν)) → X.coeff ν ∈ D i

variable {H : ℕ → Filter ι} {D : ι → Subring R} {X Y : CoefficientArray m R}

theorem PrefixControlled.mul (hx : PrefixControlled H D X) (hy : PrefixControlled H D Y) :
    PrefixControlled H D (X * Y) := by
  obtain ⟨E, hE, x⟩ := hx
  obtain ⟨F, hF, y⟩ := hy
  let pairs (p : ℕ) := Finset.antidiagonal (X.prefixLeftFinite.isPWO.image_of_monotone (cut_monotone p))
    (Y.prefixLeftFinite.isPWO.image_of_monotone (cut_monotone p))
  refine ⟨fun p γ => {i | ∀ z ∈ pairs p γ, i ∈ E p z.1 ∧ i ∈ F p z.2},
    fun p γ => (eventually_all_finset _).mpr fun z _ => inter_mem (hE p z.1) (hF p z.2), ?_⟩
  intro ν i hi
  rw [CoefficientArray.coeff_mul]
  refine (D i).sum_mem fun z hz => ?_
  obtain ⟨left, right, eq⟩ := Finset.mem_antidiagonal.mp hz
  have paired (p : ℕ) : (cut p z.1, cut p z.2) ∈ pairs p (cut p ν) :=
    Finset.mem_antidiagonal.mpr ⟨mem_image_of_mem _ left, mem_image_of_mem _ right,
      (cut_add p _ _).symm.trans (congrArg (cut p) eq)⟩
  exact (D i).mul_mem (x _ _ fun p => (hi p _ (paired p)).1) (y _ _ fun p => (hi p _ (paired p)).2)

def prefixRing (m : ℕ) (H : ℕ → Filter ι) (D : ι → Subring R) : Subring (CoefficientArray m R) where
  carrier := {X | PrefixControlled H D X}
  zero_mem' := ⟨fun _ _ => univ, fun _ _ => univ_mem, fun _ i _ => (D i).zero_mem⟩
  one_mem' := ⟨fun _ _ => univ, fun _ _ => univ_mem, fun ν i _ => (coefficientSubring m (D i)).one_mem ν⟩
  add_mem' {X Y} hx hy := by
    obtain ⟨E, hE, x⟩ := hx
    obtain ⟨F, hF, y⟩ := hy
    refine ⟨fun p γ => E p γ ∩ F p γ, fun p γ => inter_mem (hE p γ) (hF p γ), fun ν i h => ?_⟩
    rw [CoefficientArray.coeff_add]
    exact (D i).add_mem (x ν i fun p => (h p).1) (y ν i fun p => (h p).2)
  neg_mem' {X} hx := by
    obtain ⟨E, hE, x⟩ := hx
    refine ⟨E, hE, fun ν i h => ?_⟩
    rw [CoefficientArray.coeff_neg]
    exact (D i).neg_mem (x ν i h)
  mul_mem' hx hy := PrefixControlled.mul hx hy

def CommonInput (H : ℕ → Filter ι) (D : ι → Subring R) (v : R) : Prop :=
  ∃ E : ℕ → Set ι, (∀ p, E p ∈ H p) ∧ ∀ i, (∀ p, i ∈ E p) → v ∈ D i

theorem prefixRing_const {v : R} (hv : CommonInput H D v) :
    CoefficientArray.constantHom m R v ∈ prefixRing m H D := by
  obtain ⟨E, hE, read⟩ := hv
  exact ⟨fun p _ => E p, fun p _ => hE p, fun ν i h => constantHom_mem_coefficient (read i h) ν⟩

theorem prefixRing_geometric (pos : ∀ ν, X.coeff ν ≠ 0 → 0 < ν)
    (hx : X ∈ prefixRing m H D) : geometric X pos ∈ prefixRing m H D := by
  classical
  obtain ⟨E, hE, x⟩ := hx
  let M := AddSubmonoid.closure (Function.support X.coeff)
  have support : X ∈ supportSubring R M :=
    fun _ h => AddSubmonoid.subset_closure h
  have finite : PrefixLeftFinite (M : Set (FlagExponent m)) :=
    X.prefixLeftFinite.addSubmonoid_closure pos
  let pairs (p : ℕ) := Finset.antidiagonal (X.prefixLeftFinite.isPWO.image_of_monotone (cut_monotone p))
    (finite.isPWO.image_of_monotone (cut_monotone p))
  refine ⟨fun p γ => {i | ∀ z ∈ pairs p γ, i ∈ E p z.1},
    fun p γ => (eventually_all_finset _).mpr fun z _ => hE p z.1, ?_⟩
  intro γ i hi
  have pay (r : ℕ) (ν δ : FlagExponent m) (hδ : δ ∈ M) (eq : ν + δ = γ) :
      (X ^ r).coeff ν ∈ D i := by
    induction r generalizing ν δ with
    | zero =>
      rw [pow_zero]
      exact (coefficientSubring m (D i)).one_mem ν
    | succ r ih =>
      rw [pow_succ', CoefficientArray.coeff_mul]
      refine (D i).sum_mem fun z hz => ?_
      obtain ⟨left, right, sum⟩ := Finset.mem_antidiagonal.mp hz
      have rightMem : z.2 + δ ∈ M := M.add_mem ((supportSubring R M).pow_mem support r _ right) hδ
      have split : z.1 + (z.2 + δ) = γ := by rw [← add_assoc, sum, eq]
      have paired (p : ℕ) : (cut p z.1, cut p (z.2 + δ)) ∈ pairs p (cut p γ) :=
        Finset.mem_antidiagonal.mpr ⟨mem_image_of_mem _ left, mem_image_of_mem _ rightMem,
          (cut_add p _ _).symm.trans (congrArg (cut p) split)⟩
      have rightEq : z.2 + (z.1 + δ) = γ := by rw [add_left_comm, split]
      exact (D i).mul_mem (x _ _ fun p => hi p _ (paired p)) (ih _ _ (M.add_mem (support _ left) hδ) rightEq)
  obtain ⟨terms, eq⟩ := geometric_coeff X pos γ
  rw [eq]
  exact (D i).sum_mem fun r _ => pay r γ 0 M.zero_mem (add_zero γ)

theorem prefixRing_reciprocal {v : R} (hv : CommonInput H D v)
    (hx : X ∈ prefixRing m H D) : arrayReciprocal v X ∈ prefixRing m H D := by
  classical
  let T := prefixRing m H D
  by_cases positive : Nonneg X
  · obtain ⟨E, hE, x⟩ := hx
    have zero : CommonInput H D (X.coeff 0) := ⟨fun p => E p (cut p 0), fun p => hE p _, x 0⟩
    rw [arrayReciprocal_of positive]
    exact T.mul_mem (prefixRing_const hv) (prefixRing_geometric _
      (T.mul_mem (prefixRing_const hv) (T.sub_mem (prefixRing_const zero) ⟨E, hE, x⟩)))
  · rw [show arrayReciprocal v X = 0 from dite_eq_right positive]
    exact T.zero_mem

#print axioms PrefixControlled.mul
#print axioms prefixRing
#print axioms prefixRing_geometric
#print axioms prefixRing_reciprocal

end Hilbert16.CleanRoom.Series
