import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.ArrayTransportAlgebra
import Hilbert16.Retest.ChartCalculus
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.CoefficientTransport
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.ImplicitCorrection
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.ImplicitWeights
import Hilbert16.Retest.IncrementAlphabet
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
import Hilbert16.Retest.TaylorExtraction
/-!
# The full formal analytic implicit equation

The complete finite Taylor fiber splits into the nonlinear recursion fiber,
the ordinary constant term and the linear Jacobian term. Actual Taylor
extraction over common support bounds therefore vanishes at the constructed
implicit correction. Within the positive seed semigroup, this full equation
also determines the correction uniquely.
-/

noncomputable section

open scoped BigOperators

namespace Hilbert16.Retest

universe u v

variable {n : ℕ} {B : Set (FlagExponent n)}

attribute [local instance] Classical.propDecidable

private theorem prefixLeftFinite_insert_zero (hB : PrefixLeftFinite B) :
    PrefixLeftFinite (insert 0 B) := by
  simpa only [Set.singleton_union] using
    (PrefixLeftFinite.of_finite (Set.finite_singleton (0 : FlagExponent n))).union hB

/-- Outside the nonlinear implicit fiber, a full coefficient term is
either the zero-seed empty word or its unique possible singleton word. -/
theorem implicitCoefficientFiber_complement
    {g : FlagExponent n} {p : FlagExponent n × List (FlagExponent n)}
    (hp : p ∈ taylorCoefficientFiber (insert 0 B) (positiveClosureAlphabet B) g)
    (hn : p ∉ implicitCoefficientFiber B g) :
    p = (0, []) ∨ p = (0, [g]) := by
  have hseed : p.1 = 0 := by
    by_contra hne
    exact hn ⟨hp, Or.inl hne⟩
  have hlen : ¬ 2 ≤ p.2.length := fun h => hn ⟨hp, Or.inr h⟩
  rcases p with ⟨seed, word⟩
  dsimp at hseed hlen
  subst seed
  cases word with
  | nil => exact Or.inl rfl
  | cons b tail =>
      cases tail with
      | nil =>
          have hb : b = g := by simpa using hp.2.2
          subst b
          exact Or.inr rfl
      | cons a tail => simp at hlen

/-- With the ordinary constant term zero, the full finite Taylor sum
is its linear singleton contribution plus the nonlinear implicit sum. -/
theorem sum_taylorCoefficientFiber_implicit {R : Type u} [AddCommMonoid R]
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (w : FlagExponent n × List (FlagExponent n) → R) (hzero : w (0, []) = 0)
    (g : FlagExponent n) :
    extractTaylorCoefficient (prefixLeftFinite_insert_zero hB)
        (hB.positiveClosureAlphabet hpos) (positiveClosureAlphabet_positive hpos) w g =
      (if g ∈ positiveClosureAlphabet B then w (0, [g]) else 0) +
        ∑ p ∈ (finite_implicitCoefficientFiber hB hpos g).toFinset, w p := by
  classical
  let S := (finite_taylorCoefficientFiber (prefixLeftFinite_insert_zero hB)
    (hB.positiveClosureAlphabet hpos) (positiveClosureAlphabet_positive hpos) g).toFinset
  let N := (finite_implicitCoefficientFiber hB hpos g).toFinset
  have hsub : N ⊆ S := by
    intro p hp
    have hp' : p ∈ implicitCoefficientFiber B g := by simpa [N] using hp
    simpa [S] using hp'.1
  have hrest : ∀ p ∈ S, p ∉ N → p = (0, []) ∨ p = (0, [g]) := by
    intro p hp hn
    exact implicitCoefficientFiber_complement (by simpa [S] using hp)
      (by simpa [N] using hn)
  change (∑ p ∈ S, w p) = (if g ∈ positiveClosureAlphabet B then w (0, [g]) else 0) +
    ∑ p ∈ N, w p
  by_cases hg : g ∈ positiveClosureAlphabet B
  · rw [if_pos hg]
    have hs : (0, [g]) ∈ S := by
      have hp : (0, [g]) ∈ taylorCoefficientFiber (insert 0 B) (positiveClosureAlphabet B) g := by
        exact ⟨Set.mem_insert 0 B, by simpa using hg, by simp⟩
      simpa [S] using hp
    have hn : (0, [g]) ∉ N := by
      simp [N, implicitCoefficientFiber]
    have hsub' : N ⊆ S.erase (0, [g]) := by
      intro p hp
      exact Finset.mem_erase.mpr ⟨by intro he; subst p; exact hn hp, hsub hp⟩
    have heq : (∑ p ∈ N, w p) = ∑ p ∈ S.erase (0, [g]), w p := by
      apply Finset.sum_subset hsub'
      intro p hp hnot
      rcases hrest p (Finset.mem_of_mem_erase hp) hnot with hz | hs'
      · simpa [hz] using hzero
      · exact False.elim ((Finset.ne_of_mem_erase hp) hs')
    rw [← Finset.sum_erase_add S w hs, ← heq, add_comm]
  · rw [if_neg hg, zero_add]
    symm
    apply Finset.sum_subset hsub
    intro p hp hn
    rcases hrest p hp hn with hz | hs
    · simpa [hz] using hzero
    · have hp' : p ∈ taylorCoefficientFiber (insert 0 B) (positiveClosureAlphabet B) g := by
        simpa [S] using hp
      rw [hs] at hp'
      exact False.elim (hg (hp'.2.1 g (by simp)))

variable {Context : Type v} {c d : OrdinaryChart Context} {r : ℕ}

namespace OrdinaryChartMap

/-- Taylor extraction uses any enclosing raw support and any enclosing
strict-positive increment alphabet, with the same actual germ weights. -/
theorem taylorTransportHom_coeff_bounds (φ : OrdinaryChartMap c d)
    (Δ : PositiveChartIncrements n c d) {A H : Set (FlagExponent n)}
    (hA : PrefixLeftFinite A) (hH : PrefixLeftFinite H) (hposH : ∀ b ∈ H, 0 < b)
    (hΔ : Δ.support ⊆ H) (a : CoefficientArray n (ChartGerm d))
    (ha : Function.support a.coeff ⊆ A) (g : FlagExponent n) :
    (φ.taylorTransportHom Δ a).coeff g =
      extractTaylorCoefficient hA hH hposH (fun p => φ.taylorJet Δ p.2 (a.coeff p.1)) g := by
  rw [φ.taylorTransportHom_coeff_upperAlphabet Δ hH hposH hΔ a g]
  exact congrFun (coefficientTransport_raw_independent a.prefixLeftFinite hA hH hposH
    (fun p => φ.taylorJet Δ p.2) a.coeff Set.Subset.rfl ha) g

/-- Actual vector equation extraction is the complete common finite
sum of the previously constructed analytic root Taylor terms. -/
theorem rootTaylorTerm_sum_eq_extraction (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (hQ : ∀ i, Function.support (Q i).coeff ⊆ insert 0 B)
    (a : CoefficientArray n (Fin r → ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g)
    (hsub : Function.support a.coeff ⊆ positiveClosureAlphabet B) (g : FlagExponent n) :
    (fun i => (φ.taylorTransportHom (PositiveChartIncrements.ofRootDirections L a ha) (Q i)).coeff g) =
      extractTaylorCoefficient (prefixLeftFinite_insert_zero hB)
        (hB.positiveClosureAlphabet hpos) (positiveClosureAlphabet_positive hpos)
        (fun p => φ.rootTaylorTerm L p.2.length (fun i => (Q i).coeff p.1)
          (fun j => a.coeff (p.2.get j))) g := by
  classical
  funext i
  rw [φ.taylorTransportHom_coeff_bounds (PositiveChartIncrements.ofRootDirections L a ha)
    (prefixLeftFinite_insert_zero hB) (hB.positiveClosureAlphabet hpos)
    (positiveClosureAlphabet_positive hpos)
    ((PositiveChartIncrements.support_ofRootDirections_subset L a ha).trans hsub) (Q i) (hQ i) g]
  unfold extractTaylorCoefficient
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  exact (φ.rootTaylorTerm_eq_taylorJet L (fun i => (Q i).coeff p.1) a ha p.2 i).symm

/-- The full normalized extracted equation consists of minus the
correction coefficient plus its actual nonlinear recursion functional. -/
theorem normalized_root_extraction_coeff (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (hQ : ∀ i, Function.support (Q i).coeff ⊆ insert 0 B)
    (hroot : ∀ i, φ.pullback ((Q i).coeff 0) = 0)
    (hJ : J.toLinearMap = φ.rootJacobian L (fun i => (Q i).coeff 0))
    (a : CoefficientArray n (Fin r → ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g)
    (hsub : Function.support a.coeff ⊆ positiveClosureAlphabet B) (g : FlagExponent n) :
    -J.symm (fun i => (φ.taylorTransportHom
        (PositiveChartIncrements.ofRootDirections L a ha) (Q i)).coeff g) =
      -a.coeff g + implicitCoefficientFunctional hB hpos
        (fun seed degree v => φ.normalizedRootTerm L J degree (fun i => (Q i).coeff seed) v)
        a.coeff g := by
  classical
  rw [φ.rootTaylorTerm_sum_eq_extraction L Q hB hpos hQ a ha hsub g]
  let w : FlagExponent n × List (FlagExponent n) → Fin r → ChartGerm c := fun p =>
    φ.normalizedRootTerm L J p.2.length (fun i => (Q i).coeff p.1)
      (fun j => a.coeff (p.2.get j))
  have hmap : -J.symm (extractTaylorCoefficient (prefixLeftFinite_insert_zero hB)
      (hB.positiveClosureAlphabet hpos) (positiveClosureAlphabet_positive hpos)
      (fun p => φ.rootTaylorTerm L p.2.length (fun i => (Q i).coeff p.1)
        (fun j => a.coeff (p.2.get j))) g) =
      extractTaylorCoefficient (prefixLeftFinite_insert_zero hB)
        (hB.positiveClosureAlphabet hpos) (positiveClosureAlphabet_positive hpos) w g := by
    unfold extractTaylorCoefficient
    simp only [map_sum, ← Finset.sum_neg_distrib]
    rfl
  rw [hmap, sum_taylorCoefficientFiber_implicit hB hpos w
    (φ.normalizedRootTerm_degree_zero L J _ hroot _) g]
  change (if g ∈ positiveClosureAlphabet B then w (0, [g]) else 0) +
    implicitCoefficientFunctional hB hpos
      (fun seed degree v => φ.normalizedRootTerm L J degree (fun i => (Q i).coeff seed) v)
      a.coeff g = _
  congr 1
  by_cases hg : g ∈ positiveClosureAlphabet B
  · rw [if_pos hg]
    exact φ.normalizedRootTerm_degree_one L J _ hJ _
  · rw [if_neg hg]
    have hz : a.coeff g = 0 := by
      by_contra hn
      exact hg (hsub hn)
    simp [hz]

/-- The constructed correction solves every component of the actual
full Taylor-extracted analytic equation. -/
theorem analyticImplicitCorrection_solves (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (hQ : ∀ i, Function.support (Q i).coeff ⊆ insert 0 B)
    (hroot : ∀ i, φ.pullback ((Q i).coeff 0) = 0)
    (hJ : J.toLinearMap = φ.rootJacobian L (fun i => (Q i).coeff 0)) (i : Fin r) :
    φ.taylorTransportHom (PositiveChartIncrements.ofRootDirections L
      (φ.analyticImplicitCorrection L J Q hB hpos)
      (φ.analyticImplicitCorrection_positive L J Q hB hpos)) (Q i) = 0 := by
  let a := φ.analyticImplicitCorrection L J Q hB hpos
  have ha := φ.analyticImplicitCorrection_positive L J Q hB hpos
  have hsub : Function.support a.coeff ⊆ positiveClosureAlphabet B :=
    support_implicitCorrectionCoeff_subset hB hpos _
  have hcoeff (g : FlagExponent n) :
      (fun i => (φ.taylorTransportHom (PositiveChartIncrements.ofRootDirections L a ha)
        (Q i)).coeff g) = 0 := by
    have hn := φ.normalized_root_extraction_coeff L J Q hB hpos hQ hroot hJ a ha hsub g
    rw [← φ.analyticImplicitCorrection_coeff_eq L J Q hB hpos g] at hn
    have hz : -J.symm (fun i => (φ.taylorTransportHom
        (PositiveChartIncrements.ofRootDirections L a ha) (Q i)).coeff g) = 0 := by
      simpa [a] using hn
    exact J.symm.injective (by simpa using neg_eq_zero.mp hz)
  apply CoefficientArray.ext
  funext g
  exact congrFun (hcoeff g) i

/-- Any solution of the full extracted equation on the same positive
seed semigroup is the correction constructed by coefficient recursion. -/
theorem analyticImplicitCorrection_unique_of_solves (φ : OrdinaryChartMap c d)
    (L : (Fin r → ChartGerm c) →ₗ[ChartGerm c] (Fin d.dimension → ChartGerm c))
    (J : (Fin r → ChartGerm c) ≃ₗ[ChartGerm c] (Fin r → ChartGerm c))
    (Q : Fin r → CoefficientArray n (ChartGerm d))
    (hB : PrefixLeftFinite B) (hpos : ∀ b ∈ B, 0 < b)
    (hQ : ∀ i, Function.support (Q i).coeff ⊆ insert 0 B)
    (hroot : ∀ i, φ.pullback ((Q i).coeff 0) = 0)
    (hJ : J.toLinearMap = φ.rootJacobian L (fun i => (Q i).coeff 0))
    (a : CoefficientArray n (Fin r → ChartGerm c))
    (ha : ∀ g ∈ Function.support a.coeff, 0 < g)
    (hsub : Function.support a.coeff ⊆ positiveClosureAlphabet B)
    (hsol : ∀ i, φ.taylorTransportHom
      (PositiveChartIncrements.ofRootDirections L a ha) (Q i) = 0) :
    a = φ.analyticImplicitCorrection L J Q hB hpos := by
  apply implicitCorrection_unique hB hpos
    (fun seed degree v => φ.normalizedRootTerm L J degree (fun i => (Q i).coeff seed) v) a
  intro g
  have hn := φ.normalized_root_extraction_coeff L J Q hB hpos hQ hroot hJ a ha hsub g
  have hz : (fun i => (φ.taylorTransportHom
      (PositiveChartIncrements.ofRootDirections L a ha) (Q i)).coeff g) = 0 := by
    funext i
    rw [hsol i]
    rfl
  rw [hz, map_zero, neg_zero] at hn
  have heq := congrArg (fun x => a.coeff g + x) hn
  simpa only [add_zero, ← add_assoc, add_neg_cancel, zero_add] using heq

end OrdinaryChartMap

#print axioms implicitCoefficientFiber_complement
#print axioms sum_taylorCoefficientFiber_implicit
#print axioms OrdinaryChartMap.taylorTransportHom_coeff_bounds
#print axioms OrdinaryChartMap.rootTaylorTerm_sum_eq_extraction
#print axioms OrdinaryChartMap.normalized_root_extraction_coeff
#print axioms OrdinaryChartMap.analyticImplicitCorrection_solves
#print axioms OrdinaryChartMap.analyticImplicitCorrection_unique_of_solves

end Hilbert16.Retest
