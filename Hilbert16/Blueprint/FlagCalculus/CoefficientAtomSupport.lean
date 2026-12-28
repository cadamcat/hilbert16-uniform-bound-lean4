import Mathlib.Algebra.MvPolynomial.CommRing
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ImplicitFactory
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitPolynomialRefinement
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Retest.CoefficientFiber
import Hilbert16.Retest.ImplicitFiber
import Hilbert16.Retest.ImplicitReplay
import Hilbert16.Retest.PrefixSupport
/-!
# Original atoms read by a finite implicit coefficient

Every tensor variable names an actual seed no larger than the output
exponent. Recursive tensor variables have the same property because each
correction letter is a strict predecessor.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The inverse is the ordinary regular inverse. Every Taylor tensor
comes from an original selected seed in the retained exponent range.
Source: 04-calculus.tex:1038–1048. -/
def OwningTaylorAtom.AllowedAt {q : ℕ} (S : PositiveImplicitSeeds 1)
    (g : Retest.FlagExponent 1) : OwningTaylorAtom q → Prop
  | .inverse _ _ => True
  | .tensor a _ _ _ => owningExponent a ∈ insert 0 S.support ∧ owningExponent a ≤ g

theorem OwningTaylorAtom.AllowedAt.mono {q : ℕ} {S : PositiveImplicitSeeds 1}
    {g h : Retest.FlagExponent 1} (hgh : g ≤ h) (atom : OwningTaylorAtom q)
    (ha : atom.AllowedAt S g) : atom.AllowedAt S h := by
  cases atom with
  | inverse _ _ => trivial
  | tensor a d color i => exact ⟨ha.1, ha.2.trans hgh⟩

/-- The complete nonlinear fiber and the finite polynomial grammar read
only original seed tensors below the output and predecessor formulas. -/
theorem owningPolynomialStep_allowed {q : ℕ} (S : PositiveImplicitSeeds 1)
    (a : Retest.FlagExponent 1 → Fin q → OwningCoefficientPolynomial q)
    (g : Retest.FlagExponent 1)
    (input : ∀ h, h < g → ∀ i atom, atom ∈ (a h i).vars → atom.AllowedAt S h)
    (i : Fin q) (atom : OwningTaylorAtom q)
    (ha : atom ∈ (owningPolynomialStep S (implicitSeedGeometry S) a g i).vars) :
    atom.AllowedAt S g := by
  classical
  unfold owningPolynomialStep at ha
  obtain ⟨p, hp, ha⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ ha)
  have hp' : p ∈ positiveImplicitFiber S g := by simpa only [Set.Finite.mem_toFinset] using hp
  rw [MvPolynomial.vars_neg] at ha
  obtain ⟨j, _, ha⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ ha)
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with ha | ha
  · have heq : atom = OwningTaylorAtom.inverse i j := by simpa using ha
    subst atom
    trivial
  · obtain ⟨color, _, ha⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ ha)
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with ha | ha
    · have heq : atom = OwningTaylorAtom.tensor (ofLex p.1).1 p.2.length color j := by
        simpa using ha
      subst atom
      change owningExponent (ofLex p.1).1 ∈ insert 0 S.support ∧ owningExponent (ofLex p.1).1 ≤ g
      rw [owningExponent_head]
      refine ⟨hp'.1.1, ?_⟩
      rw [← hp'.1.2.2]
      exact le_add_of_nonneg_right (List.sum_nonneg
        (fun v hv => ((implicitSeedGeometry S).positive v (hp'.1.2.1 v hv)).le))
    · obtain ⟨t, _, ha⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ ha)
      have hlt := Retest.implicitCoefficientFiber_letter_lt S.positive hp' (List.get_mem p.2 t)
      exact OwningTaylorAtom.AllowedAt.mono hlt.le atom (input _ hlt (color t) atom ha)

/-- The atom-use bound holds through every finite replay, from the
genuine zero initial correction. -/
theorem owningPolynomialReplay_allowed {q : ℕ} (S : PositiveImplicitSeeds 1) (d : ℕ) :
    ∀ g i (atom : OwningTaylorAtom q), atom ∈ (owningPolynomialReplay S d g i).vars →
      atom.AllowedAt S g := by
  induction d with
  | zero => intro g i atom ha; simp [owningPolynomialReplay] at ha
  | succ d ih =>
      intro g i atom ha
      exact owningPolynomialStep_allowed S _ g (fun h _ i atom ha => ih h i atom ha) i atom ha

/-- The canonical finite formula contains no unrequested higher seed
tensor, regardless of its support-dependent replay depth.
Source: 04-calculus.tex:1038–1048,1089–1105. -/
theorem owningCoefficientPolynomial_allowed {q : ℕ} (S : PositiveImplicitSeeds 1)
    (g : Retest.FlagExponent 1) (i : Fin q) (atom : OwningTaylorAtom q)
    (ha : atom ∈ (owningCoefficientPolynomial S g i).vars) : atom.AllowedAt S g :=
  owningPolynomialReplay_allowed S _ g i atom ha

#print axioms OwningTaylorAtom.AllowedAt
#print axioms OwningTaylorAtom.AllowedAt.mono
#print axioms owningPolynomialStep_allowed
#print axioms owningPolynomialReplay_allowed
#print axioms owningCoefficientPolynomial_allowed

end Hilbert16.Blueprint
