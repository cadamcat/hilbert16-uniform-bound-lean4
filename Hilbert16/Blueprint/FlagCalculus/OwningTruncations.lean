import Hilbert16.Blueprint.FlagCalculus.ImplicitFormal
import Hilbert16.Blueprint.FlagCalculus.OuterTaylorTensors
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
/-!
# Finite simultaneous owning truncations

Every old equation has its own raw child support and cutoff. Only the
finite union of their strictly positive retained exponents is placed on
a common coefficient room.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n}
  {root : Space q} {P : OrdinaryImplicitProblem Tag F n q b root}

/-- Raw left finiteness supplies a genuine truncation beyond any requested
budget. The cutoff and child list do not depend on a test family.
Source: 03-separation.tex:66–76; 04-calculus.tex:1033–1048. -/
theorem prefix_truncation_exists {d : ℕ} {c : Space d}
    (T : PacketTree m d c) (sign : Bool) (j : Fin m) (α : Space j.val) (M : ℝ) :
    Nonempty (PrefixTruncation T sign j α M) := by
  classical
  have hfinite : (T.children sign j α ∩ Iio (M + 1)).Finite :=
    (T.children_left_finite sign j α (M + 1)).subset
      (fun a h => ⟨h.1, show a ≤ M + 1 from le_of_lt h.2⟩)
  exact ⟨{
    cutoff := M + 1
    deeper := by linarith
    terms := hfinite.toFinset
    exact_terms := by simp
  }⟩

/-- The finite raw child lists are selected separately for each equation.
Negative raw children are retained here; cleanup deletes their transition
contributions without changing these supports.
Source: 04-calculus.tex:494–537,1006–1048. -/
structure FiniteOwningTruncations (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (budget : ℝ) where
  truncation : ∀ i, PrefixTruncation (P.equation i).tree sign band 0 budget

/-- A finite square system admits simultaneous truncations before any
controlled family or numerical root is chosen. -/
theorem finite_owning_truncations_exists (P : OrdinaryImplicitProblem Tag F n q b root)
    (sign : Bool) (band : Fin m) (budget : ℝ) :
    Nonempty (FiniteOwningTruncations P sign band budget) := by
  classical
  exact ⟨⟨fun i => (prefix_truncation_exists (P.equation i).tree sign band 0 budget).some⟩⟩

namespace FiniteOwningTruncations

variable {sign : Bool} {band : Fin m} {budget : ℝ}

/-- The selected positive seed list is the finite union of the actual raw
child truncations, with zero separated as the outer equation. -/
def terms (T : FiniteOwningTruncations P sign band budget) : Finset ℝ :=
  (Finset.univ.biUnion (fun i => (T.truncation i).terms)).filter (0 < ·)

theorem mem_terms (T : FiniteOwningTruncations P sign band budget) (a : ℝ) :
    a ∈ T.terms ↔ 0 < a ∧ ∃ i, a ∈ (P.equation i).tree.children sign band 0 ∧
      a < (T.truncation i).cutoff := by
  classical
  simp only [terms, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
    true_and, (T.truncation _).exact_terms]
  tauto

theorem positive (T : FiniteOwningTruncations P sign band budget) :
    ∀ a ∈ T.terms, 0 < a := by
  intro a ha
  exact ((T.mem_terms a).mp ha).1

/-- Every positive raw exponent below the requested budget is retained.
No uniqueness count or selected subset replaces completeness. -/
theorem retains_below_budget (T : FiniteOwningTruncations P sign band budget)
    (i : Fin q) {a : ℝ} (ha : a ∈ (P.equation i).tree.children sign band 0)
    (hpos : 0 < a) (hbudget : a ≤ budget) : a ∈ T.terms := by
  exact (T.mem_terms a).mpr ⟨hpos, i, ha, hbudget.trans_lt (T.truncation i).deeper⟩

/-- An omitted positive exponent of any actual old equation lies beyond
the requested budget, regardless of the other equations' cutoffs. -/
theorem omitted_above_budget (T : FiniteOwningTruncations P sign band budget)
    (i : Fin q) {a : ℝ} (ha : a ∈ (P.equation i).tree.children sign band 0)
    (hpos : 0 < a) (homit : a ∉ T.terms) : budget < a := by
  exact lt_of_not_ge (fun h => homit (T.retains_below_budget i ha hpos h))

/-- The exact finite raw seed union feeds the existing positive implicit
factory directly. Its numerical coefficient room is a separate construction. -/
def seeds (T : FiniteOwningTruncations P sign band budget) : PositiveImplicitSeeds 1 :=
  finiteOwningSeeds T.terms T.positive

end FiniteOwningTruncations

#print axioms prefix_truncation_exists
#print axioms finite_owning_truncations_exists
#print axioms FiniteOwningTruncations.terms
#print axioms FiniteOwningTruncations.mem_terms
#print axioms FiniteOwningTruncations.positive
#print axioms FiniteOwningTruncations.retains_below_budget
#print axioms FiniteOwningTruncations.omitted_above_budget
#print axioms FiniteOwningTruncations.seeds

end Hilbert16.Blueprint
