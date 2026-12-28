import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.Correction
import Hilbert16.ExponentialMonomial.DependentPower
import Hilbert16.ExponentialMonomial.Formal
import Hilbert16.ExponentialMonomial.SupportTree
import Hilbert16.PacketCalculus.FormalRateTranslation
import Hilbert16.PacketCalculus.LocalIncrementAlgebra
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.MonomialShift
import Hilbert16.Retest.PrefixSupport
/-!
# Product of later-rate units across bands

Each band contributes the formal unit `1 + (exp(bracket) - 1)`. Those units
multiply to one packet tree, and the two lateral signs may use different
background increments. One further product with the displayed monomial keeps
the leading series `single(γ)` times that unit.
Source: 04-calculus.tex:337–350.
-/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest

variable {m n k : ℕ} {b : Space n}

/-- The packet tree of the constant series `1`. -/
def unitTree (m n : ℕ) (b : Space n) : PacketTree m n b :=
  supportTree (1 : CoefficientArray m (ComplexOrdinaryGerm b))

theorem unitTree_array (m n : ℕ) (b : Space n) (sign : Bool) :
    (unitTree m n b).array sign = 1 :=
  rfl

theorem foldl_rawProduct_array (ts : List (PacketTree m n b)) (T : PacketTree m n b)
    (sign : Bool) :
    (ts.foldl (fun acc U => rawProductTree acc U) T).array sign =
      ts.foldl (fun acc U => acc * U.array sign) (T.array sign) := by
  induction ts generalizing T with
  | nil => rfl
  | cons U ts ih =>
    simp only [List.foldl]
    rw [ih (rawProductTree T U), rawProductTree_array]

/-- A supported exponent of a series with no negative coefficient is nonnegative. -/
theorem support_nonneg {a : CoefficientArray m (ComplexOrdinaryGerm b)}
    (ha : ∀ ν : FlagExponent m, ν < 0 → a.coeff ν = 0)
    {α : FlagExponent m} (hα : α ∈ Function.support a.coeff) : 0 ≤ α :=
  le_of_not_gt fun h => (Function.mem_support.mp hα) (ha α h)

/-- The zero exponent is absent when its coefficient is zero. -/
theorem support_ne_zero {a : CoefficientArray m (ComplexOrdinaryGerm b)}
    (ha0 : a.coeff 0 = 0) {α : FlagExponent m}
    (hα : α ∈ Function.support a.coeff) : α ≠ 0 := by
  intro h
  exact (Function.mem_support.mp hα) (h ▸ ha0)

theorem coeff_sub_one (a : CoefficientArray m (ComplexOrdinaryGerm b)) (ν : FlagExponent m) :
    (a - 1).coeff ν =
      a.coeff ν - (1 : CoefficientArray m (ComplexOrdinaryGerm b)).coeff ν := by
  rw [sub_eq_add_neg, CoefficientArray.coeff_add, CoefficientArray.coeff_neg]
  rw [Pi.add_apply, Pi.neg_apply, sub_eq_add_neg]

/-- The product of two series with no negative coefficient has none either. -/
theorem mul_coeff_nonnegative (a c : CoefficientArray m (ComplexOrdinaryGerm b))
    (ha : ∀ ν : FlagExponent m, ν < 0 → a.coeff ν = 0)
    (hc : ∀ ν : FlagExponent m, ν < 0 → c.coeff ν = 0)
    {ν : FlagExponent m} (hν : ν < 0) : (a * c).coeff ν = 0 := by
  by_contra hnz
  obtain ⟨α, hα, β, hβ, hsum⟩ :=
    CoefficientArray.support_mul_subset a c (Function.mem_support.mpr hnz)
  have hsum' : α + β = ν := hsum
  have hle : 0 ≤ α + β := add_nonneg (support_nonneg ha hα) (support_nonneg hc hβ)
  rw [hsum'] at hle
  exact not_lt_of_ge hle hν

theorem sub_one_coeff_nonnegative (a : CoefficientArray m (ComplexOrdinaryGerm b))
    (ha : ∀ ν : FlagExponent m, ν < 0 → a.coeff ν = 0) :
    ∀ ν : FlagExponent m, ν < 0 → (a - 1).coeff ν = 0 := by
  intro ν hν
  rw [coeff_sub_one, CoefficientArray.coeff_one, ite_eq_right (ne_of_lt hν), sub_zero]
  exact ha ν hν

theorem sub_one_constant (a : CoefficientArray m (ComplexOrdinaryGerm b)) (ha0 : a.coeff 0 = 1) :
    (a - 1).coeff 0 = 0 := by
  rw [coeff_sub_one, CoefficientArray.coeff_one, ite_eq_left rfl, ha0, sub_self]

/-- A strictly positive series times a nonnegative series has zero constant term. -/
theorem mul_strict_coeff_zero (a c : CoefficientArray m (ComplexOrdinaryGerm b))
    (ha : ∀ ν : FlagExponent m, ν < 0 → a.coeff ν = 0) (ha0 : a.coeff 0 = 0)
    (hc : ∀ ν : FlagExponent m, ν < 0 → c.coeff ν = 0) : (a * c).coeff 0 = 0 := by
  by_contra hnz
  obtain ⟨α, hα, β, hβ, hsum⟩ :=
    CoefficientArray.support_mul_subset a c (Function.mem_support.mpr hnz)
  have hsum' : α + β = 0 := hsum
  have hαlt : 0 < α := lt_of_le_of_ne (support_nonneg ha hα) (support_ne_zero ha0 hα).symm
  have hpos : 0 + 0 < α + β :=
    add_lt_add_of_lt_of_le hαlt (support_nonneg hc hβ)
  rw [zero_add, hsum'] at hpos
  exact lt_irrefl (0 : FlagExponent m) hpos

/-- Two series of constant term one and no negative coefficient multiply to the same shape. -/
theorem mul_unit_constant (a c : CoefficientArray m (ComplexOrdinaryGerm b))
    (ha : ∀ ν : FlagExponent m, ν < 0 → a.coeff ν = 0)
    (hc : ∀ ν : FlagExponent m, ν < 0 → c.coeff ν = 0)
    (ha0 : a.coeff 0 = 1) (hc0 : c.coeff 0 = 1) : (a * c).coeff 0 = 1 := by
  have htail : ((a - 1) * c).coeff 0 = 0 :=
    mul_strict_coeff_zero (a - 1) c (sub_one_coeff_nonnegative a ha)
      (sub_one_constant a ha0) hc
  have hdecomp : (a - 1) * c + c = a * c := by
    rw [sub_mul, one_mul, sub_add_cancel]
  rw [← hdecomp, CoefficientArray.coeff_add, Pi.add_apply, htail, hc0, zero_add]

theorem one_coeff_nonnegative (ν : FlagExponent m) (hν : ν < 0) :
    (1 : CoefficientArray m (ComplexOrdinaryGerm b)).coeff ν = 0 := by
  rw [CoefficientArray.coeff_one, ite_eq_right (ne_of_lt hν)]

theorem one_coeff_constant :
    (1 : CoefficientArray m (ComplexOrdinaryGerm b)).coeff (0 : FlagExponent m) = 1 := by
  rw [CoefficientArray.coeff_one, ite_eq_left rfl]

/-- The packet tree of one band's later-rate unit. -/
def bandTransitionTree (F : FlagSignature m k) (γ : Space m) (j : Fin m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : LaterRate j → LocalIncrement j b) : PacketTree m n b :=
  transitionTree γ (monomialRateDifference F j scaleCoeff backgroundDifference)

theorem bandTransitionTree_array (F : FlagSignature m k) (γ : Space m) (j : Fin m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : LaterRate j → LocalIncrement j b) (sign : Bool) :
    (bandTransitionTree F γ j scaleCoeff backgroundDifference).array sign =
      bandCorrectionUnit F γ j scaleCoeff backgroundDifference :=
  rfl

theorem bandCorrectionUnit_nonnegative (F : FlagSignature m k) (γ : Space m) (j : Fin m)
    (scaleCoeff : LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : LaterRate j → LocalIncrement j b)
    (ν : FlagExponent m) (hν : ν < 0) :
    (bandCorrectionUnit F γ j scaleCoeff backgroundDifference).coeff ν = 0 :=
  laterMonomialUnit_nonnegative γ
    (monomialRateDifference F j scaleCoeff backgroundDifference) ν hν

/-- One transition tree for every band, in index order. -/
def bandTransitionList (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b) :
    List (PacketTree m n b) :=
  (List.finRange m).map fun j =>
    bandTransitionTree F γ j (scaleCoeff j) (backgroundDifference j)

/-- The product of every band's later-rate unit, starting from `1`. -/
def bandProductTree (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b) :
    PacketTree m n b :=
  (bandTransitionList F γ scaleCoeff backgroundDifference).foldl
    (fun acc U => rawProductTree acc U) (unitTree m n b)

theorem foldl_band_array (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (js : List (Fin m)) (acc : CoefficientArray m (ComplexOrdinaryGerm b)) (sign : Bool) :
    ((js.map fun j => bandTransitionTree F γ j (scaleCoeff j) (backgroundDifference j)).foldl
        (fun acc U => acc * U.array sign) acc) =
      js.foldl (fun acc j =>
        acc * bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)) acc := by
  induction js generalizing acc with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map, List.foldl, bandTransitionTree_array]
    exact ih (acc * bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j))

theorem bandProductTree_array (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b) (sign : Bool) :
    (bandProductTree F γ scaleCoeff backgroundDifference).array sign =
      (List.finRange m).foldl (fun acc j =>
        acc * bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)) 1 := by
  rw [bandProductTree, bandTransitionList, foldl_rawProduct_array, unitTree_array]
  exact foldl_band_array F γ scaleCoeff backgroundDifference (List.finRange m) 1 sign

theorem foldl_band_unit (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (js : List (Fin m)) (acc : CoefficientArray m (ComplexOrdinaryGerm b))
    (hacc : ∀ ν : FlagExponent m, ν < 0 → acc.coeff ν = 0) (hacc0 : acc.coeff 0 = 1) :
    (∀ ν : FlagExponent m, ν < 0 →
        (js.foldl (fun acc j =>
          acc * bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)) acc).coeff ν = 0) ∧
      (js.foldl (fun acc j =>
        acc * bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)) acc).coeff 0 = 1 := by
  induction js generalizing acc with
  | nil => exact ⟨hacc, hacc0⟩
  | cons j js ih =>
    simp only [List.foldl]
    refine ih (acc * bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)) ?_ ?_
    · intro ν hν
      exact mul_coeff_nonnegative acc
        (bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)) hacc
        (bandCorrectionUnit_nonnegative F γ j (scaleCoeff j) (backgroundDifference j)) hν
    · exact mul_unit_constant acc
        (bandCorrectionUnit F γ j (scaleCoeff j) (backgroundDifference j)) hacc
        (bandCorrectionUnit_nonnegative F γ j (scaleCoeff j) (backgroundDifference j)) hacc0
        (bandCorrectionUnit_constant F γ j (scaleCoeff j) (backgroundDifference j))

theorem bandProductTree_constant (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b) (sign : Bool) :
    ((bandProductTree F γ scaleCoeff backgroundDifference).array sign).coeff 0 = 1 := by
  rw [bandProductTree_array]
  exact (foldl_band_unit F γ scaleCoeff backgroundDifference (List.finRange m) 1
    one_coeff_nonnegative one_coeff_constant).2

theorem bandProductTree_nonnegative (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : (j : Fin m) → LaterRate j → LocalIncrement j b)
    (sign : Bool) (ν : FlagExponent m) (hν : ν < 0) :
    ((bandProductTree F γ scaleCoeff backgroundDifference).array sign).coeff ν = 0 := by
  rw [bandProductTree_array]
  exact (foldl_band_unit F γ scaleCoeff backgroundDifference (List.finRange m) 1
    one_coeff_nonnegative one_coeff_constant).1 ν hν

/-- Lateral signs may carry different background increments. Each sign is the
product of its own band units. -/
def signedBandProductTree (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : Bool → (j : Fin m) → LaterRate j → LocalIncrement j b) :
    PacketTree m n b where
  children := fun sign =>
    (bandProductTree F γ (scaleCoeff sign) (backgroundDifference sign)).children sign
  children_left_finite := fun sign j α M =>
    (bandProductTree F γ (scaleCoeff sign) (backgroundDifference sign)).children_left_finite
      sign j α M
  array := fun sign =>
    (bandProductTree F γ (scaleCoeff sign) (backgroundDifference sign)).array sign
  absent_leaf := fun sign ν j hnot =>
    (bandProductTree F γ (scaleCoeff sign) (backgroundDifference sign)).absent_leaf sign ν j hnot

theorem signedBandProductTree_array (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : Bool → (j : Fin m) → LaterRate j → LocalIncrement j b)
    (sign : Bool) :
    (signedBandProductTree F γ scaleCoeff backgroundDifference).array sign =
      (bandProductTree F γ (scaleCoeff sign) (backgroundDifference sign)).array sign :=
  rfl

theorem signedBandProductTree_constant (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : Bool → (j : Fin m) → LaterRate j → LocalIncrement j b)
    (sign : Bool) :
    ((signedBandProductTree F γ scaleCoeff backgroundDifference).array sign).coeff 0 = 1 := by
  rw [signedBandProductTree_array]
  exact bandProductTree_constant F γ (scaleCoeff sign) (backgroundDifference sign) sign

theorem signedBandProductTree_positive (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : Bool → (j : Fin m) → LaterRate j → LocalIncrement j b) :
    (signedBandProductTree F γ scaleCoeff backgroundDifference).array.IsPositive := by
  intro sign ν hν
  rw [signedBandProductTree_array]
  exact bandProductTree_nonnegative F γ (scaleCoeff sign) (backgroundDifference sign) sign ν hν

/-- The displayed monomial times the product of every band unit.
Source: 04-calculus.tex:337–346. -/
def displayedMonomialTree (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : Bool → (j : Fin m) → LaterRate j → LocalIncrement j b) :
    PacketTree m n b :=
  rawProductTree (leadingTree (b := b) γ)
    (signedBandProductTree F γ scaleCoeff backgroundDifference)

theorem displayedMonomialTree_formal (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : Bool → (j : Fin m) → LaterRate j → LocalIncrement j b)
    (sign : Bool) :
    ((displayedMonomialTree F γ scaleCoeff backgroundDifference).array sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) *
        ((signedBandProductTree F γ scaleCoeff backgroundDifference).array sign).toHahnSeries := by
  have harray :
      (displayedMonomialTree F γ scaleCoeff backgroundDifference).array sign =
        CoefficientArray.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) *
          (signedBandProductTree F γ scaleCoeff backgroundDifference).array sign := by
    simp only [displayedMonomialTree, rawProductTree_array, leadingTree, leadingArray]
  rw [harray, CoefficientArray.toHahnSeries_mul, CoefficientArray.toHahnSeries_single]

/-- The leaf at `γ` keeps ordinary coefficient one. -/
theorem displayedMonomialTree_leading (F : FlagSignature m k) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (backgroundDifference : Bool → (j : Fin m) → LaterRate j → LocalIncrement j b)
    (sign : Bool) :
    ((displayedMonomialTree F γ scaleCoeff backgroundDifference).array sign).coeff
      (exponentOfCoordinates m γ) = 1 := by
  simp only [displayedMonomialTree, rawProductTree_array, leadingTree, leadingArray]
  rw [CoefficientArray.coeff_single_mul, sub_self, signedBandProductTree_constant, one_mul]

/-- The same product, with each background increment taken from the packet atlas. -/
def packetScaleProduct {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b) :
    PacketTree m n b :=
  signedBandProductTree F γ scaleCoeff (fun sign j => backgroundIncrement C sign j)

theorem packetScaleProduct_constant {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b) (sign : Bool) :
    ((packetScaleProduct C γ scaleCoeff).array sign).coeff 0 = 1 :=
  signedBandProductTree_constant F γ scaleCoeff (fun sign j => backgroundIncrement C sign j) sign

theorem packetScaleProduct_positive {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b) :
    (packetScaleProduct C γ scaleCoeff).array.IsPositive :=
  signedBandProductTree_positive F γ scaleCoeff (fun sign j => backgroundIncrement C sign j)

theorem packetScaleProduct_formal {Tag : Type} {F : FlagSignature m k}
    (C : PacketCore Tag F n b) (γ : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b) (sign : Bool) :
    ((rawProductTree (leadingTree (b := b) γ) (packetScaleProduct C γ scaleCoeff)).array
        sign).toHahnSeries =
      HahnSeries.single (exponentOfCoordinates m γ) (1 : ComplexOrdinaryGerm b) *
        ((packetScaleProduct C γ scaleCoeff).array sign).toHahnSeries :=
  displayedMonomialTree_formal F γ scaleCoeff (fun sign j => backgroundIncrement C sign j) sign

end Hilbert16.ExponentialMonomial

#print axioms Hilbert16.ExponentialMonomial.mul_coeff_nonnegative
#print axioms Hilbert16.ExponentialMonomial.mul_unit_constant
#print axioms Hilbert16.ExponentialMonomial.bandProductTree_array
#print axioms Hilbert16.ExponentialMonomial.bandProductTree_constant
#print axioms Hilbert16.ExponentialMonomial.signedBandProductTree_positive
#print axioms Hilbert16.ExponentialMonomial.displayedMonomialTree_leading
#print axioms Hilbert16.ExponentialMonomial.displayedMonomialTree_formal
#print axioms Hilbert16.ExponentialMonomial.packetScaleProduct_formal
