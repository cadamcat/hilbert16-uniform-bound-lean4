import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedJoinData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.HeldEntryPrefixesJoin
/-! # The next native request of a prepared evaluation

The earlier request lists the fixed zero items of its core. The reached native
request pays the preparation of the earlier request. A later preparation joined to it adds only items
which are paid at the held joins.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,280–313.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint

open Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C E : PacketCore Tag F n b}

/-- Raising the side weight of the later request changes no item. -/
theorem HeldPreparationItems.raiseSideWeight {Q R : PacketRequest m n k b}
    (paid : HeldPreparationItems Q R) (weight : ℝ) :
    HeldPreparationItems Q (R.raiseSideWeight weight) :=
  ⟨⟨paid.1.labels, paid.1.uses, paid.1.normalizations, paid.1.transitions,
    paid.1.earlierTransitions⟩, paid.2⟩

/-- A later preparation joined to a native request which contains the earlier
preparation adds only paid items and entering prefixes. -/
theorem HeldPreparationItems.joinNext {P Q S : PacketRequest m n k b}
    (paid : HeldPreparationItems P S)
    (labels : P.labels ⊆ Q.labels) (uses : ∀ u ∈ P.domainUses, u ∈ Q.domainUses)
    (transitions : ∀ t ∈ P.transitions, t ∈ Q.transitions)
    (norms : P.normalizations ⊆ Q.normalizations) (joins : Q.retainedJoins = P.retainedJoins) :
    HeldPreparationItems Q (laterWordRequestJoin Q S) :=
  ⟨heldItemsCovered_laterWordRequestJoin_of_items labels uses transitions norms joins paid.1,
    heldOwnedEntryPrefixes_iff.mp (heldOwnedEntryPrefixes_laterWordRequestJoin_of_items labels uses
      transitions joins (heldOwnedEntryPrefixes_iff.mpr paid.2))⟩

/-- A native request which contains the fixed zero items pays the padded
earlier preparation as well. -/
theorem HeldPreparationItems.next {P Q S : PacketRequest m n k b}
    (paid : HeldPreparationItems (withZeros C P) S)
    (labels : P.labels ⊆ Q.labels) (uses : ∀ u ∈ P.domainUses, u ∈ Q.domainUses)
    (transitions : ∀ t ∈ P.transitions, t ∈ Q.transitions)
    (norms : P.normalizations ⊆ Q.normalizations) (joins : Q.retainedJoins = P.retainedJoins)
    (zeroLabels : fixedZeroLabels m ⊆ Q.labels) (zeroUses : ∀ u ∈ fixedZeroUses C, u ∈ Q.domainUses) :
    HeldPreparationItems Q (laterWordRequestJoin Q S) := by
  classical
  exact paid.joinNext
    (fun x mem => (Finset.mem_union.mp mem).elim (fun old => labels old) (fun zero => zeroLabels zero))
    (fun u mem => (List.mem_append.mp mem).elim (uses u) (zeroUses u)) transitions norms joins

/-- The native request behind a preparation continues with the later
preparation. The earlier request may be read in any room and at any side
weight, since the preparation reads its finite lists. -/
theorem preparedNext_held {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {P old L Q : PacketRequest m n k b} (paid : (prepare P).Refines Q)
    (shape : (prepare old).SameGrowthShape (prepare P)) (joins : Q.retainedJoins = (prepare old).retainedJoins)
    (norms : (prepare old).normalizations ⊆ Q.normalizations)
    (kept : HeldPreparationItems (prepare old) (prepare L)) :
    HeldPreparationItems Q (laterWordRequestJoin Q (prepare L)) := by
  obtain ⟨labels, uses, transitions, _⟩ := shape
  refine kept.joinNext ?_ ?_ ?_ norms joins
  · rw [labels]
    exact paid.1
  · rw [uses]
    exact paid.2.2.2.1
  · rw [transitions]
    exact paid.2.2.2.2.2.2.1

/-- The native request behind an evaluation map continues with the later
preparation at every held join. -/
theorem LooseEvaluationMap.nextHeld (M : LooseEvaluationMap C E)
    {P old L Q : PacketRequest m n k b} (paid : (M.prepare P).Refines Q)
    (shape : old.SameGrowthShape P) (joins : Q.retainedJoins = old.retainedJoins)
    (norms : old.normalizations ⊆ Q.normalizations)
    (zeros : ListsFixedZeros C old) (kept : HeldDemandsKept old L) :
    HeldPreparationItems Q (laterWordRequestJoin Q (M.prepare L)) :=
  preparedNext_held paid (M.growthControlInvariant _ _ shape).2
    (joins.trans (M.controlsLoose old).retainedJoins.symm)
    ((M.controlsLoose old).normalizations.subset.trans norms) (M.prepare_held zeros kept)

#print axioms HeldPreparationItems.next
#print axioms LooseEvaluationMap.nextHeld

end Hilbert16.Blueprint
