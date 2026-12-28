import Mathlib.Algebra.MvPolynomial.Variables
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitPolynomialRefinement
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.PrefixSupport
/-!
# Canonical implicit coefficients from different finite raw cutoffs

The finite old lists retain every raw seed below the requested budget.
Their polynomial formulas therefore agree there, including when the
automatic recursion depths differ. Actual coefficient values compare by
their finitely many original inverse and Taylor atoms.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m} {budget budget' common : ℝ}

namespace FiniteOwningTruncations

/-- The positive raw seed lists agree below any budget retained by both
truncations, even when each equation selected a different larger cutoff. -/
theorem terms_congr_below (T : FiniteOwningTruncations P sign band budget)
    (U : FiniteOwningTruncations P sign band budget')
    (hT : common ≤ budget) (hU : common ≤ budget') (a : ℝ) (ha : a ≤ common) :
    a ∈ T.terms ↔ a ∈ U.terms := by
  constructor
  · intro h
    obtain ⟨hp, i, hi, _⟩ := (T.mem_terms a).mp h
    exact U.retains_below_budget i hi hp (ha.trans hU)
  · intro h
    obtain ⟨hp, i, hi, _⟩ := (U.mem_terms a).mp h
    exact T.retains_below_budget i hi hp (ha.trans hT)

/-- One-coordinate seed membership retains its exact real exponent. -/
theorem mem_seeds (T : FiniteOwningTruncations P sign band budget)
    (g : Retest.FlagExponent 1) : g ∈ T.seeds.support ↔ (ofLex g).1 ∈ T.terms := by
  change (∃ a, a ∈ T.terms ∧ owningExponent a = g) ↔ (ofLex g).1 ∈ T.terms
  constructor
  · rintro ⟨a, ha, h⟩
    have heq : a = (ofLex g).1 := congrArg (fun v : Retest.FlagExponent 1 => (ofLex v).1) h
    exact heq ▸ ha
  · intro ha
    exact ⟨_, ha, owningExponent_head g⟩

/-- Different finite old cutoffs meet exactly the restricted seed
agreement required by implicit fiber refinement. -/
theorem seeds_congr_below (T : FiniteOwningTruncations P sign band budget)
    (U : FiniteOwningTruncations P sign band budget')
    (hT : common ≤ budget) (hU : common ≤ budget') :
    ∀ g ≤ owningExponent common, g ∈ T.seeds.support ↔ g ∈ U.seeds.support := by
  intro g hg
  rw [T.mem_seeds, U.mem_seeds]
  apply T.terms_congr_below U hT hU
  exact Prod.Lex.monotone_fst (g : ℝ ×ₗ PUnit) (toLex (common, PUnit.unit)) hg

/-- Complete actual old seed truncations produce identical correction
polynomials at every retained exponent. This is independent of their
different support-dependent replay depths.
Source: 04-calculus.tex:1038–1048,1089–1105. -/
theorem coefficient_polynomial_congr_below (T : FiniteOwningTruncations P sign band budget)
    (U : FiniteOwningTruncations P sign band budget')
    (hT : common ≤ budget) (hU : common ≤ budget') (g : Retest.FlagExponent 1)
    (hg : g ≤ owningExponent common) (i : Fin q) :
    owningCoefficientPolynomial T.seeds g i = owningCoefficientPolynomial U.seeds g i :=
  owningCoefficientPolynomial_congr_below (T.seeds_congr_below U hT hU) g hg i

end FiniteOwningTruncations

variable {C D : FiniteOwningCoefficientField P sign band}
  {J : FiniteOuterTaylorSystem C} {J' : FiniteOuterTaylorSystem D}

/-- Actual independently constructed coefficients agree on their true
rooms whenever their retained seed sets agree and the finitely many atoms
read by that coefficient agree. No agreement of arbitrary extensions or
unrequested higher seed coefficients is assumed. -/
theorem AmbientOuterTaylorSystem.coefficient_compare_finite
    (A : AmbientOuterTaylorSystem J) (A' : AmbientOuterTaylorSystem J')
    (seeds : ∀ g ≤ owningExponent common,
      g ∈ (finiteOwningSeeds C.terms C.positive).support ↔
        g ∈ (finiteOwningSeeds D.terms D.positive).support)
    (a : ℝ) (ha : owningExponent a ≤ owningExponent common) (i : Fin q)
    (z z' : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube)
    (hz' : z' ∈ D.outer.tube)
    (atoms : ∀ atom ∈ (owningCoefficientPolynomial (finiteOwningSeeds C.terms C.positive)
        (owningExponent a) i).vars, A.atomValue atom z = A'.atomValue atom z') :
    A.coefficient a z i = A'.coefficient a z' i := by
  rw [A.coefficient_polynomial a i z hz, A'.coefficient_polynomial a i z' hz']
  have hp := owningCoefficientPolynomial_congr_below seeds (owningExponent a) ha i
  change MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun atom => A.atomValue atom z) _ =
    MvPolynomial.eval₂Hom (RingHom.id ℂ) (fun atom => A'.atomValue atom z') _
  exact MvPolynomial.eval₂Hom_congr' rfl (fun atom h _ => atoms atom h) hp

#print axioms FiniteOwningTruncations.terms_congr_below
#print axioms FiniteOwningTruncations.mem_seeds
#print axioms FiniteOwningTruncations.seeds_congr_below
#print axioms FiniteOwningTruncations.coefficient_polynomial_congr_below
#print axioms AmbientOuterTaylorSystem.coefficient_compare_finite

end Hilbert16.Blueprint
