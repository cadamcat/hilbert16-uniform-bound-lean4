import Hilbert16.CleanRoom.Tools.RetestFormalMatrixRegular
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SemigroupSupport
import Hilbert16.Retest.SupportAlgebra
/-! # The regular formal inverse in the successive-prefix series ring -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Retest
open Set Classical

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The sum of the powers of a strictly positive prefix-left-finite
series has the same successive-prefix support condition. -/
theorem prefixLeftFinite_geometric (X : HahnSeries (FlagExponent m) R)
    (finite : PrefixLeftFinite X.support) (positive : 0 < X.orderTop) :
    PrefixLeftFinite (HahnSeries.SummableFamily.powers X).hsum.support := by
  have pos : ∀ g ∈ X.support, 0 < g := by
    intro g hg
    exact WithTop.coe_lt_coe.mp (positive.trans_le (HahnSeries.orderTop_le_of_coeff_ne_zero hg))
  apply (finite.addSubmonoid_closure pos).mono
  intro g hg
  obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset hg)
  rw [HahnSeries.SummableFamily.powers_of_orderTop_pos positive] at ha
  exact HahnSeries.SummableFamily.support_pow_subset_closure X a ha

/-- A nonnegative prefix-left-finite series with unit constant term is
already a unit of the prefix-left-finite subring, not merely of the
larger Hahn ring. Its geometric inverse retains the full support rule. -/
theorem prefixSeries_inverse_onSubmonoid (X : prefixSeriesSubring m R)
    (A : AddSubmonoid (FlagExponent m)) (support : X.val.support ⊆ A)
    (nonnegative : ∀ g ∈ X.val.support, 0 ≤ g)
    (nonzero : X.val.coeff 0 ≠ 0) (constant : IsUnit (X.val.coeff 0)) :
    ∃ Y : prefixSeriesSubring m R, X * Y = 1 ∧ Y.val.support ⊆ A := by
  obtain ⟨u,hu⟩ := constant
  let r : R := ↑u⁻¹
  have orderTop : X.val.orderTop = (0 : FlagExponent m) := HahnSeries.orderTop_eq_of_le nonzero nonnegative
  have Xne : X.val ≠ 0 := by intro eq; apply nonzero; rw [eq]; rfl
  have order : X.val.order = 0 := WithTop.coe_eq_zero.mp ((HahnSeries.order_eq_orderTop_of_ne_zero Xne).trans orderTop)
  have lead : X.val.leadingCoeff = X.val.coeff 0 := by simp only [HahnSeries.leadingCoeff,orderTop,WithTop.recTopCoe_coe]
  have inv : r * X.val.leadingCoeff = 1 := by
    rw [lead,← hu]
    exact u.inv_mul
  let c : prefixSeriesSubring m R := ⟨HahnSeries.single 0 r,
    (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent m))).mono HahnSeries.support_single_subset⟩
  let y : prefixSeriesSubring m R := 1 - c * X
  have pos : 0 < y.val.orderTop := by
    change 0 < (1 - HahnSeries.single 0 r * X.val).orderTop
    exact HahnSeries.unit_aux X.val inv 0 (by rw [order,zero_add])
  let Z : prefixSeriesSubring m R := ⟨(HahnSeries.SummableFamily.powers y.val).hsum,
    prefixLeftFinite_geometric y.val y.property pos⟩
  have eq : X * (c * Z) = 1 := by
    apply Subtype.ext
    have geometric := HahnSeries.SummableFamily.one_sub_self_mul_hsum_powers pos
    change (1 - (1 - c.val * X.val)) * Z.val = 1 at geometric
    rw [sub_sub_cancel] at geometric
    change X.val * (c.val * Z.val) = 1
    rw [mul_left_comm,← mul_assoc]
    exact geometric
  have cSupport : c.val.support ⊆ A := by
    intro g hg
    have gz : g ∈ ({0} : Set (FlagExponent m)) := HahnSeries.support_single_subset hg
    rcases Set.mem_singleton_iff.mp gz with rfl
    exact A.zero_mem
  have ySupport : y.val.support ⊆ A := by
    intro g hg
    change g ∈ ((1 : HahnSeries (FlagExponent m) R) - c.val * X.val).support at hg
    rw [sub_eq_add_neg] at hg
    rcases HahnSeries.support_add_subset _ _ hg with one | neg
    · have single := HahnSeries.support_single_subset (a := (0 : FlagExponent m)) (r := (1 : R))
      have gz : g ∈ ({0} : Set (FlagExponent m)) := single (by
        simpa only [HahnSeries.single_zero_one] using one)
      rcases Set.mem_singleton_iff.mp gz with rfl
      exact A.zero_mem
    · obtain ⟨a,ha,b,hb,rfl⟩ := HahnSeries.support_mul_subset (HahnSeries.support_neg_subset _ neg)
      exact A.add_mem (cSupport ha) (support hb)
  have zSupport : Z.val.support ⊆ A := by
    intro g hg
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (HahnSeries.SummableFamily.support_hsum_subset hg)
    rw [HahnSeries.SummableFamily.powers_of_orderTop_pos pos] at ha
    exact (AddSubmonoid.closure_le.mpr ySupport) (HahnSeries.SummableFamily.support_pow_subset_closure y.val a ha)
  refine ⟨c * Z,eq,?_⟩
  intro g hg
  obtain ⟨a,ha,b,hb,rfl⟩ := HahnSeries.support_mul_subset hg
  exact A.add_mem (cSupport ha) (zSupport hb)

/-- A nonnegative prefix-left-finite series with unit constant term is
already a unit of the prefix-left-finite series subring. -/
theorem prefixSeries_isUnit_of_constant (X : prefixSeriesSubring m R)
    (nonnegative : ∀ g ∈ X.val.support, 0 ≤ g)
    (nonzero : X.val.coeff 0 ≠ 0) (constant : IsUnit (X.val.coeff 0)) : IsUnit X := by
  obtain ⟨Y,eq,_⟩ := prefixSeries_inverse_onSubmonoid X ⊤ (fun _ _ => trivial) nonnegative nonzero constant
  exact IsUnit.of_mul_eq_one Y eq

/-- The Hahn inverse of a regular nonnegative prefix-left-finite array
is itself the unchanged-coefficient embedding of a genuine array. -/
theorem CoefficientArray.inverse_exists_of_constant (X : CoefficientArray m R)
    (nonnegative : ∀ g ∈ X.toHahnSeries.support, 0 ≤ g)
    (nonzero : X.coeff 0 ≠ 0) (constant : IsUnit (X.coeff 0)) :
    ∃ Y : CoefficientArray m R, Y.toHahnSeries = Ring.inverse X.toHahnSeries := by
  let X' := (CoefficientArray.seriesRingEquiv m R) X
  have unit := prefixSeries_isUnit_of_constant X' nonnegative nonzero constant
  have ux : IsUnit X := unit.map (CoefficientArray.seriesRingEquiv m R).symm.toRingHom
  refine ⟨Ring.inverse X,?_⟩
  have uxH : IsUnit X.toHahnSeries := ux.map CoefficientArray.toHahnSeriesHom
  have product : X.toHahnSeries * (Ring.inverse X).toHahnSeries = 1 := by
    rw [← CoefficientArray.toHahnSeries_mul,Ring.mul_inverse_cancel _ ux,CoefficientArray.toHahnSeries_one]
  calc
    (Ring.inverse X).toHahnSeries = 1 * (Ring.inverse X).toHahnSeries := (one_mul _).symm
    _ = _ := by rw [← Ring.inverse_mul_cancel _ uxH,mul_assoc,product,mul_one]

/-- The pure formal inverse can be selected with its exponents still in
any additive submonoid containing the original series support. -/
theorem CoefficientArray.inverse_exists_onSubmonoid (X : CoefficientArray m R)
    (A : AddSubmonoid (FlagExponent m)) (support : X.toHahnSeries.support ⊆ A)
    (nonnegative : ∀ g ∈ X.toHahnSeries.support, 0 ≤ g)
    (nonzero : X.coeff 0 ≠ 0) (constant : IsUnit (X.coeff 0)) :
    ∃ Y : CoefficientArray m R, Y.toHahnSeries = Ring.inverse X.toHahnSeries ∧ Y.toHahnSeries.support ⊆ A := by
  let X' := (CoefficientArray.seriesRingEquiv m R) X
  obtain ⟨Y,product,supported⟩ := prefixSeries_inverse_onSubmonoid X' A support nonnegative nonzero constant
  let U := (CoefficientArray.seriesRingEquiv m R).symm Y
  have mul : X.toHahnSeries * U.toHahnSeries = 1 := congrArg Subtype.val product
  have unit := IsUnit.of_mul_eq_one U.toHahnSeries mul
  refine ⟨U,?_,supported⟩
  calc
    U.toHahnSeries = 1 * U.toHahnSeries := (one_mul _).symm
    _ = _ := by rw [← Ring.inverse_mul_cancel _ unit,mul_assoc,mul,mul_one]

#print axioms prefixLeftFinite_geometric
#print axioms prefixSeries_inverse_onSubmonoid
#print axioms CoefficientArray.inverse_exists_onSubmonoid
#print axioms prefixSeries_isUnit_of_constant
#print axioms CoefficientArray.inverse_exists_of_constant

end Hilbert16.Retest
