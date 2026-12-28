import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.FlagSequences.ExtensionComparisons
import Hilbert16.FlagSequences.Extensions
import Hilbert16.FlagSequences.HeightBounds
import Hilbert16.FlagSequences.LogComparisons
import Hilbert16.FlagSequences.LogarithmInsertion
/-!
# Controlled dependent nodes during logarithmic refinement

New dependent nodes retain both a finite height above a reference and a
positive lower logarithmic comparison. Exact extensions compose these data.
-/

noncomputable section

namespace Hilbert16.FlagSequences

open Hilbert16.Blueprint Set Filter
open scoped Topology

/-- An exact extension whose new dependent nodes have controlled height
relative to the selected values of one fixed reference sequence.
Source: 02-flags.tex:132–156,165–177. -/
structure ControlledFlagExtension {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (T : ℕ → ℝ) extends RetainingExtension A where
  dimension_balance : ordinaryCount + freeCount = n + k
  dependent_origin : ∀ j, j ∉ Set.range signature.freeNode →
    (∃ i, i ∉ Set.range F.freeNode ∧ oldNode i = j) ∨
    (LowerLog (fun q => flag.sequence.scale q j) (T ∘ subsequence) ∧
      ∃ N : ℕ, HeightBound (fun q => flag.sequence.scale q j) (T ∘ subsequence) N)

/-- The identity creates no new dependent node. -/
def ControlledFlagExtension.refl {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (T : ℕ → ℝ) : ControlledFlagExtension A T where
  toRetainingExtension := RetainingExtension.refl A
  dimension_balance := rfl
  dependent_origin j hj := Or.inl ⟨j, hj, rfl⟩

/-- Restricting the actual sequence creates no new dependent node. -/
def ControlledFlagExtension.restrict {m k n : ℕ} {F : FlagSignature m k}
    (A : OrdinaryFlag F n) (T : ℕ → ℝ) (σ : ℕ → ℕ) (hσ : StrictMono σ) :
    ControlledFlagExtension A T where
  toRetainingExtension := RetainingExtension.restrict A σ hσ
  dimension_balance := rfl
  dependent_origin j hj := Or.inl ⟨j, hj, rfl⟩

/-- Lower and upper reference comparisons compose along the exact extension
subsequence maps. -/
def ControlledFlagExtension.trans {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {T : ℕ → ℝ} (E : ControlledFlagExtension A T)
    (D : ControlledFlagExtension E.flag (T ∘ E.subsequence)) : ControlledFlagExtension A T where
  toRetainingExtension := E.toRetainingExtension.trans D.toRetainingExtension
  dimension_balance := D.dimension_balance.trans E.dimension_balance
  dependent_origin := by
    intro j hj
    rcases D.dependent_origin j hj with ⟨i, hi, rfl⟩ | hnew
    · rcases E.dependent_origin i hi with ⟨a, ha, hmap⟩ | ⟨hlower, N, hheight⟩
      · exact Or.inl ⟨a, ha, congrArg D.oldNode hmap⟩
      · exact Or.inr ⟨extension_lowerLog_retained D.toFlagExtension hlower,
          N, extension_heightBound_retained D.toFlagExtension hheight⟩
    · exact Or.inr hnew

/-- An actual logarithm insertion creates no dependent node except the
converted parent, whose two reference comparisons are retained exactly.
Source: 02-flags.tex:120–156. -/
def FreeResidualInsertion.controlled {m k n : ℕ} {F : FlagSignature m k}
    {A : OrdinaryFlag F n} {selected : Fin k} (I : FreeResidualInsertion A selected)
    {T : ℕ → ℝ} {N : ℕ}
    (hlower : LowerLog (fun q => A.sequence.scale q (F.freeNode selected)) T)
    (hheight : HeightBound (fun q => A.sequence.scale q (F.freeNode selected)) T N) :
    ControlledFlagExtension A T where
  toRetainingExtension := I.retaining
  dimension_balance := I.dimension_balance
  dependent_origin := by
    intro j hj
    by_cases hold : j ∈ Set.range I.oldNode
    · obtain ⟨i, rfl⟩ := hold
      by_cases hi : i ∈ Set.range F.freeNode
      · have hsame : i = F.freeNode selected := by
          by_contra hne
          exact hj ((I.free_preservation i hi).mpr hne)
        subst i
        exact Or.inr ⟨extension_lowerLog_retained I.toFlagExtension hlower,
          N, extension_heightBound_retained I.toFlagExtension hheight⟩
      · exact Or.inl ⟨i, hi, rfl⟩
    · exact (hj (I.new_free j hold)).elim

#print axioms ControlledFlagExtension.refl
#print axioms ControlledFlagExtension.restrict
#print axioms ControlledFlagExtension.trans
#print axioms FreeResidualInsertion.controlled

end Hilbert16.FlagSequences
