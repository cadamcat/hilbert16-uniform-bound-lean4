import Mathlib.Algebra.Order.BigOperators.Group.List
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransport
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FiniteJet
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.JetProduct
import Hilbert16.Retest.OrdinaryGerm
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.Support
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorAlgebra
import Hilbert16.Retest.TaylorExtraction
import Hilbert16.Retest.TaylorWordProduct
/-!
# Taylor evaluation of ordinary coefficient germs

An ordinary germ is placed at exponent zero, then evaluated by the proved
Taylor transport ring map. Its coefficients are finite positive word sums,
its constant coefficient is ordinary pullback, and coordinate germs become
their ordinary values plus the selected positive increments.
-/

noncomputable section

open Filter
open scoped BigOperators Topology Pointwise

namespace Hilbert16.Retest

universe u v

variable {n : ℕ}

namespace CoefficientArray

/-- An ordinary coefficient embedded at exponent zero with finite support. -/
def constantHom (n : ℕ) (R : Type u) [Ring R] : R →+* CoefficientArray n R where
  toFun r :=
    { coeff := (HahnSeries.C r : HahnSeries (FlagExponent n) R).coeff
      prefixLeftFinite :=
        (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent n))).mono
          HahnSeries.support_single_subset }
  map_zero' := by
    apply toHahnSeries_injective
    exact map_zero HahnSeries.C
  map_one' := by
    apply toHahnSeries_injective
    exact map_one HahnSeries.C
  map_add' r s := by
    apply toHahnSeries_injective
    exact map_add HahnSeries.C r s
  map_mul' r s := by
    apply toHahnSeries_injective
    exact map_mul HahnSeries.C r s

@[simp]
theorem coeff_constantHom {R : Type u} [Ring R] (r : R) (g : FlagExponent n) :
    (constantHom n R r).coeff g = if g = 0 then r else 0 := by
  change (HahnSeries.single (0 : FlagExponent n) r).coeff g = _
  by_cases hg : g = 0 <;> simp [HahnSeries.coeff_single, hg]

/-- An embedded ordinary coefficient has no nonzero exponent in its support. -/
theorem support_constantHom_subset {R : Type u} [Ring R] (r : R) :
    Function.support (constantHom n R r).coeff ⊆ {0} :=
  HahnSeries.support_single_subset

end CoefficientArray

/-- Strict-positive letters represent exponent zero only by the empty word. -/
theorem coefficientWords_zero {Γ : Type u} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {B : Set Γ} (hpos : ∀ b ∈ B, 0 < b) :
    coefficientWords B 0 = {[]} := by
  ext word
  constructor
  · rintro ⟨hletters, hsum⟩
    by_cases hw : word = []
    · exact hw
    · have hp : 0 < word.sum := List.sum_pos word (fun b hb => hpos b (hletters b hb)) hw
      exact False.elim ((ne_of_gt hp) hsum)
  · intro hw
    have hw' : word = [] := hw
    subst word
    exact ⟨by simp, rfl⟩

namespace ChartGerm

variable {Context : Type v} {c : OrdinaryChart Context}

/-- An independent coordinate as an actual analytic germ in its ambient chart. -/
def coordinate (i : Fin c.dimension) : ChartGerm c :=
  ofFun (fun z => z i) ((ContinuousLinearMap.proj i :
    (Fin c.dimension → ℝ) →L[ℝ] ℝ).analyticAt _)

/-- Ambient coordinate derivatives have the actual Kronecker values. -/
theorem coordinateDerivative_coordinate (i j : Fin c.dimension) :
    coordinateDerivative i (coordinate j) = constantHom c (if i = j then 1 else 0) := by
  classical
  apply germHom_injective c
  change ((fun z => fderiv ℝ (fun y : Fin c.dimension → ℝ => y j) z (Pi.single i 1)) :
    Germ (𝓝 c.point) ℝ) =
      ((fun _ : Fin c.dimension → ℝ => if i = j then (1 : ℝ) else 0) : Germ (𝓝 c.point) ℝ)
  apply Germ.coe_eq.mpr
  filter_upwards [] with z
  change fderiv ℝ (ContinuousLinearMap.proj j :
    (Fin c.dimension → ℝ) →L[ℝ] ℝ) z (Pi.single i 1) = _
  rw [ContinuousLinearMap.fderiv]
  simp [Pi.single_apply, eq_comm]

end ChartGerm

namespace OrdinaryChartMap

variable {Context : Type v} {c d : OrdinaryChart Context}

/-- Evaluate an ordinary analytic germ using its constant coefficient
embedding and the actual finite Taylor transport. -/
def taylorGermRingHom (φ : OrdinaryChartMap c d) (Δ : PositiveChartIncrements n c d) :
    ChartGerm d →+* CoefficientArray n (ChartGerm c) :=
  (φ.taylorTransportRingHom Δ).comp (CoefficientArray.constantHom n (ChartGerm d))

/-- Every ordinary-germ Taylor coefficient is its actual finite word sum,
including when the embedded source germ is zero. -/
theorem taylorGermRingHom_coeff (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (f : ChartGerm d) (g : FlagExponent n) :
    (φ.taylorGermRingHom Δ f).coeff g =
      ∑ word ∈ (finite_coefficientWords Δ.prefixLeftFinite.isPWO Δ.support_positive g).toFinset,
        φ.taylorJet Δ word f := by
  classical
  have hbound := CoefficientArray.transport_coeff_of_support_subset
    (CoefficientArray.constantHom n (ChartGerm d) f)
    (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent n)))
    Δ.prefixLeftFinite Δ.support_positive (fun p => φ.taylorJet Δ p.2)
    (CoefficientArray.support_constantHom_subset f)
  change ((CoefficientArray.constantHom n (ChartGerm d) f).transport Δ.prefixLeftFinite
    Δ.support_positive (fun p => φ.taylorJet Δ p.2)).coeff g = _
  rw [congrFun hbound g]
  change extractTaylorCoefficient
    (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent n)))
    Δ.prefixLeftFinite Δ.support_positive
    (fun p => φ.taylorJet Δ p.2 ((CoefficientArray.constantHom n (ChartGerm d) f).coeff p.1)) g = _
  unfold extractTaylorCoefficient
  apply Finset.sum_bij (fun p _ => p.2)
  · intro p hp
    have hp' : p ∈ taylorCoefficientFiber {0} Δ.support g := by simpa using hp
    have hz : p.1 = 0 := hp'.1
    have hw : p.2 ∈ coefficientWords Δ.support g :=
      ⟨hp'.2.1, by simpa only [hz, zero_add] using hp'.2.2⟩
    simpa using hw
  · intro p hp q hq hpq
    have hp' : p ∈ taylorCoefficientFiber {0} Δ.support g := by simpa using hp
    have hq' : q ∈ taylorCoefficientFiber {0} Δ.support g := by simpa using hq
    exact Prod.ext ((show p.1 = 0 from hp'.1).trans (show q.1 = 0 from hq'.1).symm) hpq
  · intro word hw
    have hw' : word ∈ coefficientWords Δ.support g := by simpa using hw
    have hp : (0, word) ∈ taylorCoefficientFiber {0} Δ.support g :=
      ⟨rfl, hw'.1, by simpa only [zero_add] using hw'.2⟩
    exact ⟨(0, word), by simpa using hp, rfl⟩
  · intro p hp
    have hp' : p ∈ taylorCoefficientFiber {0} Δ.support g := by simpa using hp
    have hz : p.1 = 0 := hp'.1
    rw [CoefficientArray.coeff_constantHom, if_pos hz]

/-- Only the strict-positive increment semigroup can occur in an ordinary
germ's Taylor evaluation. -/
theorem support_taylorGermRingHom_subset (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (f : ChartGerm d) :
    Function.support (φ.taylorGermRingHom Δ f).coeff ⊆
      (AddSubmonoid.closure Δ.support : Set (FlagExponent n)) := by
  intro g hg
  have hbound := φ.support_taylorTransportHom_subset Δ
    (CoefficientArray.constantHom n (ChartGerm d) f)
  rcases hbound hg with ⟨raw, hr, inc, hi, rfl⟩
  have hz : raw = 0 := CoefficientArray.support_constantHom_subset f hr
  simpa only [hz, zero_add] using hi

/-- At exponent zero, an ordinary germ's Taylor evaluation is exactly its
ordinary analytic pullback. -/
@[simp]
theorem taylorGermRingHom_coeff_zero (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (f : ChartGerm d) :
    (φ.taylorGermRingHom Δ f).coeff 0 = φ.pullback f := by
  classical
  have hW : (finite_coefficientWords Δ.prefixLeftFinite.isPWO Δ.support_positive 0).toFinset =
      {[]} := by
    ext word
    simp only [Set.Finite.mem_toFinset, Finset.mem_singleton]
    rw [coefficientWords_zero Δ.support_positive]
    rfl
  rw [taylorGermRingHom_coeff, hW, Finset.sum_singleton, taylorJet_nil]
  rfl

/-- A coordinate has only its empty-word value and its first increment
coefficient; every higher Taylor word vanishes. -/
theorem taylorJet_coordinate (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (j : Fin d.dimension)
    (word : List (FlagExponent n)) :
    φ.taylorJet Δ word (ChartGerm.coordinate j) =
      match word with
      | [] => φ.pullback (ChartGerm.coordinate j)
      | [a] => (Δ.value j).coeff a
      | _ :: _ :: _ => 0 := by
  classical
  cases word with
  | nil => rw [taylorJet_nil]; rfl
  | cons a tail =>
      rw [taylorJet_eq_normalization_mul, unnormalizedTaylorJet_cons]
      have hd (i : Fin d.dimension) :
          ChartGerm.coordinateDerivativeHom i (ChartGerm.coordinate j) =
            ChartGerm.constantHom d (if i = j then 1 else 0) :=
        ChartGerm.coordinateDerivative_coordinate i j
      simp_rw [hd, unnormalizedTaylorJet_eq_factorial_mul, taylorJet_constant]
      cases tail with
      | nil => simp [ChartGerm.taylorNormalization, apply_ite]
      | cons b tail => simp

/-- Ordinary coordinate substitution consists of its base value plus the
chosen strict-positive increment array. -/
theorem taylorGermRingHom_coordinate (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) (j : Fin d.dimension) :
    φ.taylorGermRingHom Δ (ChartGerm.coordinate j) =
      CoefficientArray.constantHom n (ChartGerm c) (φ.pullback (ChartGerm.coordinate j)) +
        Δ.value j := by
  classical
  apply CoefficientArray.ext
  funext g
  rw [taylorGermRingHom_coeff, CoefficientArray.coeff_add, Pi.add_apply,
    CoefficientArray.coeff_constantHom]
  let W := (finite_coefficientWords Δ.prefixLeftFinite.isPWO Δ.support_positive g).toFinset
  change (∑ word ∈ W, _) = _
  calc
    _ = ∑ word ∈ W,
        ((if word = [] then φ.pullback (ChartGerm.coordinate j) else 0) +
          (if word = [g] then (Δ.value j).coeff g else 0)) := by
      apply Finset.sum_congr rfl
      intro word hw
      have hw' : word ∈ coefficientWords Δ.support g := by simpa [W] using hw
      cases word with
      | nil => simp
      | cons a tail =>
          cases tail with
          | nil =>
              have ha : a = g := by simpa using hw'.2
              simp [taylorJet_coordinate, ha]
          | cons b tail => simp [taylorJet_coordinate]
    _ = (if g = 0 then φ.pullback (ChartGerm.coordinate j) else 0) +
        (if g ∈ Δ.support then (Δ.value j).coeff g else 0) := by
      simp [Finset.sum_add_distrib, W, coefficientWords, eq_comm]
    _ = _ := by
      by_cases hg : g ∈ Δ.support
      · simp [hg]
      · have hz : (Δ.value j).coeff g = 0 := by
          by_contra hne
          exact hg (Set.mem_iUnion.mpr ⟨j, hne⟩)
        simp [hg, hz]

end OrdinaryChartMap

#print axioms CoefficientArray.constantHom
#print axioms coefficientWords_zero
#print axioms ChartGerm.coordinateDerivative_coordinate
#print axioms OrdinaryChartMap.taylorGermRingHom
#print axioms OrdinaryChartMap.taylorGermRingHom_coeff
#print axioms OrdinaryChartMap.support_taylorGermRingHom_subset
#print axioms OrdinaryChartMap.taylorGermRingHom_coeff_zero
#print axioms OrdinaryChartMap.taylorJet_coordinate
#print axioms OrdinaryChartMap.taylorGermRingHom_coordinate

end Hilbert16.Retest
