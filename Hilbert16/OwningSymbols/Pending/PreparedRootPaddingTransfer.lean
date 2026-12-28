import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Tails
/-! # Held demands under an announcement of the owning roots

Source: 04-calculus.tex:101–127,245–268,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private tailRequested_isPrefix from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p j : Fin m}
  {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p 0 g)
  {L R : PacketRequest m n k b} (hL : PrefixTailRequest p 0 L) (hR : PrefixTailRequest p 0 R)

/-- The selected band's two root labels may already occur in the input to
its preparation. The membership of its prepared items stays the same. -/
def PacketTailCore.RootPaddingItems : Prop :=
  ∀ R (hR : PrefixTailRequest p 0 R),
    let A := T.demand (tailRequested p 0 R) (tailRequested_isPrefix hR)
    let B := T.demand R hR
    A.labels = B.labels ∧ (∀ u, u ∈ A.domainUses ↔ u ∈ B.domainUses) ∧
      (∀ t, t ∈ A.transitions ↔ t ∈ B.transitions)

private theorem rootPadding_withZeros (padded : T.RootPaddingItems) (R : PacketRequest m n k b)
    (hR : PrefixTailRequest p 0 R) :
    let A := withZeros C (T.demand (tailRequested p 0 R) (tailRequested_isPrefix hR))
    let B := withZeros C (T.demand R hR)
    A.labels = B.labels ∧ (∀ u, u ∈ A.domainUses ↔ u ∈ B.domainUses) ∧
      (∀ t, t ∈ A.transitions ↔ t ∈ B.transitions) := by
  classical
  obtain ⟨labels, uses, transitions⟩ := padded R hR
  refine ⟨congrArg (fun ls => ls ∪ fixedZeroLabels m) labels, fun u => ?_, transitions⟩
  change (u ∈ _ ++ fixedZeroUses C) ↔ (u ∈ _ ++ fixedZeroUses C)
  exact List.mem_append.trans ((or_congr (uses u) Iff.rfl).trans List.mem_append.symm)

/-- The actual selected demand inherits held item coverage from its use
on the request with its two owning root labels. -/
theorem PacketTailCore.heldItems_of_rootPadding (padded : T.RootPaddingItems)
    (held : HeldItemsCovered (withZeros C (T.demand (tailRequested p 0 L) (tailRequested_isPrefix hL)))
      (T.demand (tailRequested p 0 R) (tailRequested_isPrefix hR))) :
    HeldItemsCovered (withZeros C (T.demand L hL)) (T.demand R hR) := by
  obtain ⟨oldLabels, oldUses, oldTransitions⟩ := rootPadding_withZeros T padded L hL
  obtain ⟨newLabels, newUses, newTransitions⟩ := padded R hR
  have joins := (T.demand_loose _ (tailRequested_isPrefix hL)).retainedJoins.trans
    (T.demand_loose L hL).retainedJoins.symm
  have oldNorms := (T.demand_loose _ (tailRequested_isPrefix hL)).normalizations.trans
    (T.demand_loose L hL).normalizations.symm
  have newNorms := (T.demand_loose _ (tailRequested_isPrefix hR)).normalizations.trans
    (T.demand_loose R hR).normalizations.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j joined l used touch
    exact oldLabels ▸ held.labels j (joins.symm ▸ joined) l (newLabels.symm ▸ used) touch
  · intro j joined u used touch
    exact (oldUses u).mp (held.uses j (joins.symm ▸ joined) u ((newUses u).mpr used) touch)
  · intro j joined n used
    exact (held.normalizations j (joins.symm ▸ joined) n (newNorms.symm ▸ used)).imp
      (fun old => oldNorms ▸ old) id
  · intro j joined t used touch fresh
    exact oldLabels ▸ held.transitions j (joins.symm ▸ joined) t ((newTransitions t).mpr used) touch
      (fun old => fresh ((oldTransitions t).mp old))
  · intro j joined t used touch
    exact (oldTransitions t).mp (held.earlierTransitions j (joins.symm ▸ joined) t ((newTransitions t).mpr used) touch)

/-- The entering prefix proof at the rooted requests has the same reads
in the actual selected demand. -/
theorem PacketTailCore.ownedEntries_of_rootPadding (padded : T.RootPaddingItems)
    (entries : OwnedEntryPrefixesAt j (withZeros C (T.demand (tailRequested p 0 L) (tailRequested_isPrefix hL)))
      (T.demand (tailRequested p 0 R) (tailRequested_isPrefix hR))) :
    OwnedEntryPrefixesAt j (withZeros C (T.demand L hL)) (T.demand R hR) := by
  obtain ⟨oldLabels, oldUses, oldTransitions⟩ := rootPadding_withZeros T padded L hL
  obtain ⟨newLabels, newUses, newTransitions⟩ := padded R hR
  obtain ⟨labels, uses, transitions⟩ := entries
  refine ⟨?_, ?_, ?_⟩
  · intro l used fresh depth
    exact oldLabels ▸ labels l (newLabels.symm ▸ used) (fun old => fresh (oldLabels ▸ old)) depth
  · intro u used fresh owned later
    exact (uses u ((newUses u).mpr used) (fun old => fresh ((oldUses u).mp old)) owned later).imp id
      (fun old => oldLabels ▸ old)
  · intro t used fresh depth
    exact oldLabels ▸ transitions t ((newTransitions t).mpr used) (fun old => fresh ((oldTransitions t).mp old)) depth

#print axioms PacketTailCore.heldItems_of_rootPadding
#print axioms PacketTailCore.ownedEntries_of_rootPadding

end Hilbert16.OwningSymbols
