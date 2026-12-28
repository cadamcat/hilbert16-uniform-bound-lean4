import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.AmbientAtomGerms
import Hilbert16.Blueprint.FlagCalculus.AmbientOwningCoefficients
import Hilbert16.Blueprint.FlagCalculus.CoefficientAtomSupport
import Hilbert16.Blueprint.FlagCalculus.CoefficientPolynomials
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOuterTaylorSystem
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorSystem.FiniteOwningCoefficientField
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagCalculus.OwningApproximation.OwningExponent
import Hilbert16.Blueprint.FlagCalculus.RawTruncationRefinement
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.Retest.PrefixSupport
/-!
# Intrinsic actual coefficient germs across finite raw cutoffs

The compiler reads only retained original atoms. Their actual lifted
overlaps identify every retained coefficient germ without a separate
atom-agreement assumption.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

theorem finiteOwningSeeds_mem_exponent (terms : Finset ℝ) (positive : ∀ a ∈ terms, 0 < a)
    (a : ℝ) : owningExponent a ∈ (finiteOwningSeeds terms positive).support ↔ a ∈ terms := by
  change (∃ v, v ∈ terms ∧ owningExponent v = owningExponent a) ↔ a ∈ terms
  constructor
  · rintro ⟨v, hv, he⟩
    have h : v = a := congrArg (fun g : Retest.FlagExponent 1 => (ofLex g).1) he
    exact h ▸ hv
  · intro ha
    exact ⟨a, ha, rfl⟩

theorem finiteOwningSeeds_mem_insert (terms : Finset ℝ) (positive : ∀ a ∈ terms, 0 < a)
    (a : ℝ) : owningExponent a ∈ insert 0 (finiteOwningSeeds terms positive).support ↔
      a ∈ insert 0 terms := by
  classical
  constructor
  · rintro (hz | ha)
    · have h : a = 0 := congrArg (fun g : Retest.FlagExponent 1 => (ofLex g).1) hz
      exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr ((finiteOwningSeeds_mem_exponent terms positive a).mp ha))
  · intro ha
    rcases Finset.mem_insert.mp ha with hz | ha
    · left; subst a; rfl
    · right; exact (finiteOwningSeeds_mem_exponent terms positive a).mpr ha

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}
  {sign : Bool} {band : Fin m} {common : ℝ}
  {C D : FiniteOwningCoefficientField P sign band}
  {J : FiniteOuterTaylorSystem C} {J' : FiniteOuterTaylorSystem D}

namespace AmbientOuterTaylorSystem

variable (A : AmbientOuterTaylorSystem J) (A' : AmbientOuterTaylorSystem J')

/-- Original old lifted data alone identify every actual retained
coefficient on the common room. Supports may differ above the budget;
neither atom equality nor off-room equality is a new premise.
Source: 04-calculus.tex:1033–1048,1089–1105. -/
theorem coefficient_overlap (lift : C.lift = D.lift)
    (seeds : ∀ g ≤ owningExponent common,
      g ∈ (finiteOwningSeeds C.terms C.positive).support ↔
        g ∈ (finiteOwningSeeds D.terms D.positive).support)
    (a : ℝ) (ha : owningExponent a ≤ owningExponent common) (i : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube) :
    A.coefficient a z i = A'.coefficient a z i := by
  apply A.coefficient_compare_finite A' seeds a ha i z z hz.1 hz.2
  intro atom hatom
  have allowed := owningCoefficientPolynomial_allowed
    (finiteOwningSeeds C.terms C.positive) (owningExponent a) i atom hatom
  cases atom with
  | inverse row column => exact A.inverse_atom_overlap A' lift row column z hz
  | tensor seed degree color row =>
      have allowed' : owningExponent seed ∈ insert 0
          (finiteOwningSeeds D.terms D.positive).support := by
        rcases allowed.1 with hz | hs
        · exact Or.inl hz
        · exact Or.inr ((seeds _ (allowed.2.trans ha)).mp hs)
      exact A.tensor_atom_overlap A' lift seed
        ((finiteOwningSeeds_mem_insert C.terms C.positive seed).mp allowed.1)
        ((finiteOwningSeeds_mem_insert D.terms D.positive seed).mp allowed')
        degree color row z hz

/-- The actual smooth independent coefficient germs are canonical as
the finite raw truncations deepen. -/
theorem coefficient_germ (lift : C.lift = D.lift)
    (seeds : ∀ g ≤ owningExponent common,
      g ∈ (finiteOwningSeeds C.terms C.positive).support ↔
        g ∈ (finiteOwningSeeds D.terms D.positive).support)
    (a : ℝ) (ha : owningExponent a ≤ owningExponent common) (i : Fin q)
    (z : ComplexSpace (n + k) × ComplexSpace q) (hz : z ∈ C.outer.tube ∩ D.outer.tube) :
    (fun v => A.coefficient a v i) =ᶠ[𝓝 z] (fun v => A'.coefficient a v i) := by
  filter_upwards [(C.outer.tube_open.inter D.outer.tube_open).mem_nhds hz] with v hv
  exact A.coefficient_overlap A' lift seeds a ha i v hv

end AmbientOuterTaylorSystem

#print axioms finiteOwningSeeds_mem_exponent
#print axioms finiteOwningSeeds_mem_insert
#print axioms AmbientOuterTaylorSystem.coefficient_overlap
#print axioms AmbientOuterTaylorSystem.coefficient_germ

end Hilbert16.Blueprint
