import Hilbert16.Blueprint.FlagCalculus.CanonicalCoefficientGerms
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.ImplicitPolynomialRefinement
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.OwningTruncations
import Hilbert16.Blueprint.FlagCalculus.RawTruncationRefinement
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.PrefixSupport
/-!
# Canonical owning seeds from the full original raw supports

The full seed set is chosen before any finite raw cutoff or numerical
room. Every sufficiently deep finite old truncation computes exactly the
same retained coefficient polynomial.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} (P : OrdinaryImplicitProblem Tag F n q b root)

/-- All original positive owning children, retaining every old equation.
No finite numerical room is part of this definition. -/
def fullOwningSeedValues (sign : Bool) (band : Fin m) : Set ℝ :=
  {a | 0 < a ∧ ∃ i, a ∈ (P.equation i).tree.children sign band 0}

/-- The finite union of original raw left-finite child sets remains
left-finite after restricting to positive exponents. -/
theorem fullOwningSeedValues_left_finite (sign : Bool) (band : Fin m) (M : ℝ) :
    (fullOwningSeedValues P sign band ∩ Iic M).Finite := by
  have h := Set.finite_univ.biUnion (fun (i : Fin q) _ =>
    (P.equation i).tree.children_left_finite sign band 0 M)
  apply h.subset
  rintro a ⟨⟨hp, i, hi⟩, hM⟩
  exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Set.mem_univ i, hi, hM⟩⟩

/-- A single canonical support for the entire actual owning correction.
It can be infinite, but each bounded real exponent request is finite.
Source: 04-calculus.tex:1038–1048. -/
def fullOwningSeeds (sign : Bool) (band : Fin m) : PositiveImplicitSeeds 1 where
  support := owningExponent '' fullOwningSeedValues P sign band
  prefixLeftFinite := by
    refine ⟨?_, fun _ => True.intro⟩
    intro M
    apply (fullOwningSeedValues_left_finite P sign band M).subset
    rintro a ⟨⟨_, ⟨v, hv, rfl⟩, rfl⟩, hM⟩
    exact ⟨hv, hM⟩
  positive := by
    rintro _ ⟨a, ha, rfl⟩
    change (toLex (0, PUnit.unit) : ℝ ×ₗ PUnit) < toLex (a, PUnit.unit)
    exact Prod.Lex.left _ _ ha.1

theorem fullOwningSeeds_mem (sign : Bool) (band : Fin m) (g : Retest.FlagExponent 1) :
    g ∈ (fullOwningSeeds P sign band).support ↔
      0 < (ofLex g).1 ∧ ∃ i, (ofLex g).1 ∈ (P.equation i).tree.children sign band 0 := by
  change (∃ a, a ∈ fullOwningSeedValues P sign band ∧ owningExponent a = g) ↔ _
  constructor
  · rintro ⟨a, ha, he⟩
    have h : a = (ofLex g).1 := congrArg (fun v : Retest.FlagExponent 1 => (ofLex v).1) he
    exact h ▸ ha
  · intro ha
    exact ⟨_, ha, owningExponent_head g⟩

namespace FiniteOwningTruncations

variable {P} {sign : Bool} {band : Fin m} {budget : ℝ}

/-- Every actual old finite truncation agrees with the full original
seed set on its entire retained budget. -/
theorem full_seeds_congr_below (T : FiniteOwningTruncations P sign band budget) :
    ∀ g ≤ owningExponent budget,
      g ∈ T.seeds.support ↔ g ∈ (fullOwningSeeds P sign band).support := by
  intro g hg
  rw [T.mem_seeds, fullOwningSeeds_mem]
  have hbudget : (ofLex g).1 ≤ budget :=
    Prod.Lex.monotone_fst (g : ℝ ×ₗ PUnit) (toLex (budget, PUnit.unit)) hg
  constructor
  · intro ha
    obtain ⟨hp, i, hi, _⟩ := (T.mem_terms _).mp ha
    exact ⟨hp, i, hi⟩
  · rintro ⟨hp, i, hi⟩
    exact T.retains_below_budget i hi hp hbudget

/-- The finite-room coefficient compiler computes the same formula as
the full original owning support, with no infinite numerical series.
Source: 04-calculus.tex:1038–1048,1089–1105. -/
theorem coefficient_polynomial_full (T : FiniteOwningTruncations P sign band budget)
    (g : Retest.FlagExponent 1) (hg : g ≤ owningExponent budget) (i : Fin q) :
    owningCoefficientPolynomial T.seeds g i =
      owningCoefficientPolynomial (fullOwningSeeds P sign band) g i :=
  owningCoefficientPolynomial_congr_below T.full_seeds_congr_below g hg i

end FiniteOwningTruncations

#print axioms fullOwningSeedValues
#print axioms fullOwningSeedValues_left_finite
#print axioms fullOwningSeeds
#print axioms fullOwningSeeds_mem
#print axioms FiniteOwningTruncations.full_seeds_congr_below
#print axioms FiniteOwningTruncations.coefficient_polynomial_full

end Hilbert16.Blueprint
