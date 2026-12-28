import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Formal
import Hilbert16.ExponentialMonomial.SupportTree
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
/-!
# Later-rate correction of a displayed monomial

One transition multiplies the single exponent `γ` by the formal unit
`1 + (exp(bracket) - 1)`. The unit has constant term one and no negative
exponent. Its support supplies the packet children, so the leading leaf
coefficient stays one.
Source: 04-calculus.tex:335–350.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {m n : ℕ} {b : Space n} {j : Fin m}

/-- The formal unit at one later-rate transition. -/
def transitionUnit (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) : PairedArray m n b :=
  fun _ => laterMonomialUnit γ difference

theorem transitionUnit_constant (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) (sign : Bool) :
    ((transitionUnit γ difference) sign).coeff 0 = 1 :=
  laterMonomialUnit_constant γ difference

theorem transitionUnit_positive (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) :
    (transitionUnit γ difference).IsPositive :=
  fun _ ν hν => laterMonomialUnit_nonnegative γ difference ν hν

/-- The packet tree of that unit. Children are the coordinates in its support. -/
def transitionTree (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) : PacketTree m n b :=
  supportTree (laterMonomialUnit γ difference)

/-- The displayed monomial times the later-rate unit. -/
def correctedTree (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) : PacketTree m n b :=
  rawProductTree (leadingTree (b := b) γ) (transitionTree γ difference)

theorem correctedTree_array (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) (sign : Bool) :
    (correctedTree γ difference).array sign =
      CoefficientArray.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) *
        laterMonomialUnit γ difference := by
  simp only [correctedTree, rawProductTree_array, transitionTree, supportTree_array,
    leadingTree, leadingArray]

/-- The Hahn series is the single exponent `γ` times the later-rate unit.
Source: 04-calculus.tex:335–346. -/
theorem correctedTree_formal (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) (sign : Bool) :
    ((correctedTree γ difference).array sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) *
        (laterMonomialUnit γ difference).toHahnSeries := by
  rw [correctedTree_array, CoefficientArray.toHahnSeries_mul, CoefficientArray.toHahnSeries_single]

/-- The leaf at `γ` keeps ordinary coefficient one. -/
theorem correctedTree_leading (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) (sign : Bool) :
    ((correctedTree γ difference).array sign).coeff (exponentOfCoordinates m γ) = 1 := by
  rw [correctedTree_array, CoefficientArray.coeff_single_mul, sub_self,
    laterMonomialUnit_constant, one_mul]

/-- A zero flag exponent is the zero coordinate tuple. -/
theorem space_of_zero_exponent {m : ℕ} {ν : Space m}
    (hν : exponentOfCoordinates m ν = 0) : ν = 0 := by
  have h := congrArg (exponentCoordinates m) hν
  rw [exponentCoordinates_ofCoordinates] at h
  have h0 : exponentCoordinates m (0 : FlagExponent m) = 0 := by
    simpa [exponentOfCoordinates_zero] using exponentCoordinates_ofCoordinates m (0 : Space m)
  exact h.trans h0

/-- Before the owning band, the later-rate unit has only the zero child,
and only on the zero prefix. Source: 04-calculus.tex:337–346. -/
theorem transitionTree_child_before (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) (sign : Bool)
    (i : Fin m) (hi : i < j) (α : Space i.val) {a : ℝ}
    (ha : a ∈ (transitionTree γ difference).children sign i α) :
    (∀ t : Fin i.val, α t = 0) ∧ a = 0 := by
  have ha' : a ∈ nextCoordinates
      (Function.support (laterMonomialUnit γ difference).coeff) i α := by
    simpa [transitionTree, supportTree] using ha
  obtain ⟨ν, hν, hprefix, hlast⟩ := exists_exponent_of_nextCoordinates i α a ha'
  have hcoeff : (laterMonomialUnit γ difference).coeff (exponentOfCoordinates m ν) ≠ 0 :=
    Function.mem_support.mp hν
  rcases laterMonomialUnit_support γ difference (exponentOfCoordinates m ν) hcoeff with hz | hp
  · have hν0 : ν = 0 := space_of_zero_exponent hz
    refine ⟨?_, ?_⟩
    · intro t
      have ht := congrFun hprefix t
      rw [hν0, takePrefix_apply] at ht
      simpa using ht.symm
    · rw [← hlast, hν0]
      simp
  · refine ⟨?_, ?_⟩
    · intro t
      have hidx : (⟨t.val, lt_trans t.isLt i.isLt⟩ : Fin m) < j := lt_trans t.isLt hi
      have hcoord := hp.1 ⟨t.val, lt_trans t.isLt i.isLt⟩ hidx
      have hzero : ν ⟨t.val, lt_trans t.isLt i.isLt⟩ = 0 := by
        simpa [exponentCoordinates_ofCoordinates] using hcoord
      have ht := congrFun hprefix t
      rw [takePrefix_apply] at ht
      exact ht.symm.trans hzero
    · have hzero : ν i = 0 := by
        simpa [exponentCoordinates_ofCoordinates] using hp.1 i hi
      exact hlast.symm.trans hzero

/-- At the owning band the prefix is zero and the child coordinate is nonnegative.
The constant term contributes zero; every other supported exponent is strictly positive there.
Source: 04-calculus.tex:337–346. -/
theorem transitionTree_owning_child (γ : Space m)
    (difference : LaterRate j → LocalIncrement j b) (sign : Bool)
    (α : Space j.val) {a : ℝ}
    (ha : a ∈ (transitionTree γ difference).children sign j α) :
    (∀ t : Fin j.val, α t = 0) ∧ 0 ≤ a := by
  have ha' : a ∈ nextCoordinates
      (Function.support (laterMonomialUnit γ difference).coeff) j α := by
    simpa [transitionTree, supportTree] using ha
  obtain ⟨ν, hν, hprefix, hlast⟩ := exists_exponent_of_nextCoordinates j α a ha'
  have hcoeff : (laterMonomialUnit γ difference).coeff (exponentOfCoordinates m ν) ≠ 0 :=
    Function.mem_support.mp hν
  rcases laterMonomialUnit_support γ difference (exponentOfCoordinates m ν) hcoeff with hz | hp
  · have hν0 : ν = 0 := space_of_zero_exponent hz
    refine ⟨?_, ?_⟩
    · intro t
      have ht := congrFun hprefix t
      rw [hν0, takePrefix_apply] at ht
      simpa using ht.symm
    · rw [← hlast, hν0]
      simp
  · refine ⟨?_, ?_⟩
    · intro t
      have hidx : (⟨t.val, lt_trans t.isLt j.isLt⟩ : Fin m) < j := t.isLt
      have hzero : ν ⟨t.val, lt_trans t.isLt j.isLt⟩ = 0 := by
        simpa [exponentCoordinates_ofCoordinates] using hp.1 ⟨t.val, lt_trans t.isLt j.isLt⟩ hidx
      have ht := congrFun hprefix t
      rw [takePrefix_apply] at ht
      exact ht.symm.trans hzero
    · have hpos : 0 < ν j := by
        simpa [exponentCoordinates_ofCoordinates] using hp.2
      exact le_of_lt (hpos.trans_eq hlast)

end Hilbert16.ExponentialMonomial

#print axioms Hilbert16.ExponentialMonomial.transitionUnit_constant
#print axioms Hilbert16.ExponentialMonomial.transitionUnit_positive
#print axioms Hilbert16.ExponentialMonomial.correctedTree_formal
#print axioms Hilbert16.ExponentialMonomial.correctedTree_leading
#print axioms Hilbert16.ExponentialMonomial.space_of_zero_exponent
#print axioms Hilbert16.ExponentialMonomial.transitionTree_child_before
#print axioms Hilbert16.ExponentialMonomial.transitionTree_owning_child
