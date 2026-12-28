import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.RootHeldItems
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.Pending.ArithmeticHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held demands of a root preparation with the packet's fixed zero items

The guarded part of a request announces the signed zero labels. A main
occurrence below a zero prefix then reads an announced label of the same
earlier request, and the root preparation keeps every held demand.
Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:95–127,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open private heldUnionWithZeros entriesUnionWithZeros from Hilbert16.OwningSymbols.Pending.ArithmeticHeldWithZeros
open private OwnedEntryPrefixesAt.monoEarlier from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {L R : PacketRequest m n k b}

private theorem guardedPart_keepsOwnedEntryPrefixesAt {j : Fin m} (entry : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (guardedPart L) (guardedPart R) := by
  obtain ⟨labels, uses, transitions⟩ := entry
  refine ⟨?_, ?_, ?_⟩
  · intro x listed fresh deeper
    have asked : x ∈ R.labels := (guardedPart_label_cases listed).resolve_right
      (fun zero => fresh (guardedPart_zeros L zero))
    exact guardedPart_label (labels x asked (fun old => fresh (guardedPart_label old)) deeper)
  · intro u used fresh owned later
    obtain ⟨asked, paid⟩ := mem_guardedPart.mp used
    exact (uses u asked (fun old => fresh (mem_guardedPart.mpr ⟨old, paid⟩)) owned later).imp
      id guardedPart_label
  · intro t asked fresh deeper
    exact guardedPart_label (transitions t asked fresh deeper)

private theorem guardedPart_keepsOwnedEntryPrefixes (owned : HeldOwnedEntryPrefixes L R) :
    HeldOwnedEntryPrefixes (guardedPart L) (guardedPart R) :=
  fun j joined => guardedPart_keepsOwnedEntryPrefixesAt (owned j joined)

/-- The announced zero labels pay the zero alternative of the main guarded
occurrences before the tail preparation. -/
private theorem guardedPart_mainEntryPrefixes (owned : HeldOwnedEntryPrefixes L R) :
    HeldMainEntryPrefixes (guardedPart L) (guardedPart R) := by
  apply (guardedPart_keepsOwnedEntryPrefixes owned).mainEntries (guardedPart_guarded R)
  intro j joined u asked fresh main later entry zero
  let d := min u.label.1.val (j.val + 1)
  have below : d < m := (min_le_right _ _).trans_lt ((Nat.succ_le_of_lt (Fin.lt_def.mp later)).trans_lt u.owner.isLt)
  let band : Fin m := ⟨d, below⟩
  have listed : (u.sign, (⟨band.castSucc, 0⟩ : PacketLabel m)) ∈ fixedZeroLabels m := by
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨⟨u.sign, ⟨band.castSucc, 0⟩, none, band, .band⟩, ?_, rfl⟩
    exact List.mem_flatMap.mpr ⟨u.sign, by cases u.sign <;> simp,
      List.mem_map.mpr ⟨band, List.mem_finRange band, rfl⟩⟩
  have eq : entry = (⟨band.castSucc, 0⟩ : PacketLabel m) := Sigma.ext rfl (heq_of_eq zero)
  exact guardedPart_zeros L
    ((congrArg (fun label : PacketLabel m => (u.sign, label) ∈ fixedZeroLabels m) eq).mpr listed)

/-- The guarded derivative tail reads main uses. The outer union restores
the entire request and draws on the fixed zero items already announced. -/
theorem rootPrepare_heldItemsWithZeros (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D ⟨0, hm⟩ 0 g) (held : T.HeldWithZeros)
    (kept : WordsItemsKept L R) (owned : HeldOwnedEntryPrefixes L R) :
    HeldItemsCovered (withZeros C (rootPrepare hm T L)) (rootPrepare hm T R) := by
  have joins : L.retainedJoins = (T.demand (guardedPart L) (rootTailRequest hm _)).retainedJoins :=
    (T.demand_loose (guardedPart L) (rootTailRequest hm _)).retainedJoins.symm
  apply heldUnionWithZeros joins (heldItemsCovered_refine_left (withZeros_refines C L) rfl kept.2)
  exact held.covered (rootTailRequest hm _) (rootTailRequest hm _)
    (fun _ => guardedPart_onlyMain R) ⟨kept.1, guardedPart_heldItems kept.2⟩
    (fun j joined _ j' single => by
      have eq := Finset.mem_singleton.mp single
      subst j'
      exact guardedPart_mainEntryPrefixes owned j joined)

/-- The same guarded tail supplies the entering prefixes of its actual
prepared request, with the original background uses in the outer union. -/
theorem rootPrepare_ownedEntryPrefixesWithZeros (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D ⟨0, hm⟩ 0 g) (held : T.HeldWithZeros)
    (kept : WordsItemsKept L R) (owned : HeldOwnedEntryPrefixes L R) :
    HeldOwnedEntryPrefixes (withZeros C (rootPrepare hm T L)) (rootPrepare hm T R) := by
  have guardedKept : WordsItemsKept (guardedPart L) (guardedPart R) :=
    ⟨kept.1, guardedPart_heldItems kept.2⟩
  intro j joined
  have joins : (rootPrepare hm T L).retainedJoins = L.retainedJoins :=
    (rootPrepare_loose hm T L).retainedJoins
  have prior : j ∈ L.retainedJoins := joins ▸ joined
  have paid := held.entriesAt (rootTailRequest hm (guardedPart L)) (rootTailRequest hm (guardedPart R))
    (fun _ => guardedPart_onlyMain R) guardedKept prior
    (fun j' mem => by
      have eq := Finset.mem_singleton.mp mem
      subst j'
      exact guardedPart_mainEntryPrefixes owned j prior)
    (guardedPart_keepsOwnedEntryPrefixesAt (owned j prior))
  exact entriesUnionWithZeros (OwnedEntryPrefixesAt.monoEarlier (owned j prior) (withZeros_refines C L)) paid

/-- The root preparation of a tail with the held laws keeps every held
demand of an earlier request. -/
theorem rootPrepare_keepsHeld (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D ⟨0, hm⟩ 0 g) (held : T.HeldWithZeros) :
    PreparationKeepsHeld C (rootPrepare hm T) := by
  refine PreparationKeepsHeld.of_withZeros (rootPrepare_refines hm T) ?_
  intro L R kept
  have owned : HeldOwnedEntryPrefixes L R := heldOwnedEntryPrefixes_iff.mpr kept.entries
  exact ⟨rootPrepare_heldItemsWithZeros hm T held kept.wordsItems owned,
    heldOwnedEntryPrefixes_iff.mp (rootPrepare_ownedEntryPrefixesWithZeros hm T held kept.wordsItems owned)⟩

#print axioms rootPrepare_keepsHeld

end Hilbert16.IndependentDerivatives
