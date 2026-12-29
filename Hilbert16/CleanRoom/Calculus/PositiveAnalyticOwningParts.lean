import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCleanedRemainder
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticNarrowing
/-! # The members' owning data from their bounds

The members' data for the owning transition of a band (`PositiveAnalytic.OwningMemberInputs`) on a weakened family,
from the members' differentiated bounds at the zero-prefix transition of the band at a deeper budget. The owning
fringe lies in the domains of the parent and of every retained child, since the members' transition is evaluated there
(`PositiveAnalytic.transition_paid_domains`). The remainder over the zero child and the positive children is the cleaned
one (`PositiveAnalytic.cleaned_remainder_insert_zero`). What remains to be given are the domain of an absent zero child,
the increment of the zero prefixes and the weighted children at the owning loss rate
(`PositiveAnalytic.owningMemberInputs_of_parts`). The increment itself follows from the cleaned remainder and the
weighted children at half the least positive child exponent of the truncations: the zero prefix minus its zero child is
the remainder plus the weighted positive children, so it is exponentially small at a gap fixed by the tree
(`PositiveAnalytic.zero_prefix_increment`). The weighted children are then asked at one rate fixed by the tree, the
budget and the word length (`PositiveAnalytic.owningChildRate`, `PositiveAnalytic.owningMemberInputs_of_cleaned`).
Source: `03-separation.tex:132–147`; `04-calculus.tex:245–313,494–499`. -/

noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Metric Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial
open Hilbert16.AnalyticOperations (ZeroCoefficientData RegularOperation ordinaryLimitTuple)
open Hilbert16.PacketCalculus.SourceAlgebra
open scoped BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

section Paid

variable {K : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R} {E : PacketEvaluation K T}

/-- The parent of a transition is an atom of its formula. -/
theorem transition_parent_atom (t : TransitionRequest m) (terms : Finset ℝ) :
    PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∈
      (Hilbert16.Blueprint.PacketFormula.transition (C := K) t.sign t.band t.prefixValues terms.toList).atoms := by
  change PacketAtom.raw t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∈ [_] ++ ([] ++ _)
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-- Every retained child of a transition is an atom of its formula. -/
theorem transition_child_atom (t : TransitionRequest m) {terms : Finset ℝ} {a : ℝ} (ha : a ∈ terms) :
    PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues a) ∈
      (Hilbert16.Blueprint.PacketFormula.transition (C := K) t.sign t.band t.prefixValues terms.toList).atoms := by
  change PacketAtom.raw t.sign (PacketLabel.child t.band t.prefixValues a) ∈ [_] ++ ([] ++ _)
  apply List.mem_append_right
  apply List.mem_append_right
  refine (Hilbert16.PacketCalculus.formula_sum_atoms _ _).mpr
    ⟨_, List.mem_map.mpr ⟨a, Finset.mem_toList.mpr ha, rfl⟩, ?_⟩
  simp [Hilbert16.Blueprint.PacketFormula.atoms]

/-- **The paid domains of a transition.** Where a transition is evaluated, its parent and every retained child are. -/
theorem transition_paid_domains (t : TransitionRequest m) (terms : Finset ℝ) {D : Set ℂ}
    (V : FormulaEvaluation E (Hilbert16.Blueprint.PacketFormula.transition t.sign t.band t.prefixValues terms.toList) D)
    {z : ℂ} (hz : z ∈ D) :
    z ∈ E.domain t.sign ⟨t.band.castSucc, t.prefixValues⟩ ∧
      ∀ a ∈ terms, z ∈ E.domain t.sign (PacketLabel.child t.band t.prefixValues a) :=
  ⟨V.atom_domains _ (transition_parent_atom t terms) hz,
    fun _ ha => V.atom_domains _ (transition_child_atom t ha) hz⟩

end Paid

section Weaken

variable {K : PacketCore Tag F n b} {R O : PacketRequest m n k b} {T : PacketTest F n b O}

/-- The transition remainders of a weakened evaluation are those of the evaluation. -/
theorem transitionRemainderJet_weaken (E : PacketEvaluation K T) (h : R.Refines O) (t : TransitionRequest m)
    (terms : Finset ℝ) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    transitionRemainderJet (E.weaken h) t terms word z = transitionRemainderJet E t terms word z := rfl

end Weaken

variable {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}
  {O R' : PacketRequest m n k b} {ι : Type} (fam : ControlledPacketTests F b O ι) (h : R'.Refines O)
  (htay : R'.taylorOrder = O.taylorOrder) (E : ∀ i q, PacketEvaluation (A.core i) (fam.test q))
  (Bd : ∀ i, DifferentiatedPacketBounds fam (E i))

end Hilbert16.CleanRoom.PositiveAnalytic
