import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Pending.FringeTail
import Hilbert16.IndependentDerivatives.RootPreparation
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.FactorEntryPrefixNext
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Entering prefixes of the derivative's fringe requests

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:291–313,356–402.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open private fringeRequest from Hilbert16.IndependentDerivatives.Pending.FringeTail
open private labelAtDepth_snoc enteringTransitionPrefix
  from Hilbert16.OwningSymbols.Pending.FactorEntryPrefixNext
open private labelAtDepth_congr from Hilbert16.OwningSymbols.Pending.BandParentEntries
open private heldDemandsKept_atJoin from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {L R : PacketRequest m n k b} {j : Fin m}

private theorem fringeChildEntry (kept : HeldItemsCovered L R) (entries : HeldMainEntryPrefixes L R)
    (joined : j ∈ L.retainedJoins) (t : TransitionRequest m) (asked : t ∈ R.transitions)
    (fresh : t ∉ L.transitions) (later : j < t.band) (a : ℝ) :
    let x := PacketLabel.child t.band t.prefixValues a
    (t.sign, labelAtDepth x (j.val + 1)
      ((Nat.succ_le_of_lt (Fin.lt_def.mp later)).trans (Nat.le_succ _))) ∈ L.labels := by
  dsimp only
  rw [labelAtDepth_snoc _ _ (Nat.succ_le_of_lt (Fin.lt_def.mp later))]
  exact enteringTransitionPrefix kept entries joined asked fresh later

private theorem fringeSourceLabels_entering (V : PacketAtlas Tag F n b)
    (kept : HeldItemsCovered L R) (entries : HeldMainEntryPrefixes L R) (joined : j ∈ L.retainedJoins)
    {x : Bool × PacketLabel m} (asked : x ∈ (fringeTailSourceRequest V R).labels)
    (fresh : x ∉ (fringeTailSourceRequest V L).labels) (deeper : j.val + 1 < x.2.1.val) :
    (x.1, enteringPrefix j x.2 deeper) ∈ (fringeTailSourceRequest V L).labels := by
  classical
  apply Finset.mem_union_left
  rcases Finset.mem_union.mp asked with listed | generated
  · exact (entries j joined).1 x listed (fun old => fresh (Finset.mem_union_left _ old)) deeper
  · obtain ⟨t, transition, label⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp generated)
    have new : t ∉ L.transitions := fun old => fresh (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t, old, label⟩)))
    rcases (mem_transitionLabels V t x).mp label with rfl | ⟨a, _, _, rfl⟩
    · exact (entries j joined).2.2 t transition new deeper
    · have later : j < t.band := Fin.lt_def.mpr (Nat.lt_of_succ_lt_succ deeper)
      exact fringeChildEntry kept entries joined t transition new later a

private theorem fringeGeneratedUse_entering (V : PacketAtlas Tag F n b)
    (kept : HeldItemsCovered L R) (entries : HeldMainEntryPrefixes L R) (joined : j ∈ L.retainedJoins)
    {u : PacketDomainUse m} (asked : u ∈ R.transitions.flatMap (transitionChildUses V))
    (fresh : u ∉ (fringeTailSourceRequest V L).domainUses) (later : j < u.owner) :
    (u.sign, labelAtDepth u.label (min u.label.1.val (j.val + 1)) (min_le_left _ _)) ∈
      (fringeTailSourceRequest V L).labels := by
  classical
  apply Finset.mem_union_left
  obtain ⟨t, transition, use⟩ := List.mem_flatMap.mp asked
  have new : t ∉ L.transitions := fun old => fresh
    (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, old, use⟩))
  unfold transitionChildUses at use
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp use
  let child := PacketLabel.child t.band t.prefixValues a
  have depth : j.val + 1 ≤ child.1.val :=
    (Nat.succ_le_of_lt (Fin.lt_def.mp later)).trans (Nat.le_succ _)
  have eq := labelAtDepth_congr child (min_eq_right depth)
    (hd := min_le_left child.1.val (j.val + 1)) (he := depth)
  exact (congrArg (fun label : PacketLabel m => (t.sign, label) ∈ L.labels) eq).mpr
    (fringeChildEntry kept entries joined t transition new later a)

/-- The selected prefix of a generated fringe read is the prefix already
announced at its transition's parent. -/
theorem fringeTailSourceRequest_heldEntryPrefixes (V : PacketAtlas Tag F n b)
    (kept : HeldItemsCovered L R) (entries : HeldMainEntryPrefixes L R) :
    HeldMainEntryPrefixes (fringeTailSourceRequest V L) (fringeTailSourceRequest V R) := by
  intro j joined
  obtain ⟨_, uses, transitions⟩ := entries j joined
  refine ⟨fun _ => fringeSourceLabels_entering V kept entries joined, ?_, ?_⟩
  · intro u used fresh main later
    rcases List.mem_append.mp used with listed | generated
    · exact Finset.mem_union_left _ (uses u listed (fun old => fresh (List.mem_append_left _ old)) main later)
    · exact fringeGeneratedUse_entering V kept entries joined generated fresh later
  · intro t asked fresh deeper
    exact Finset.mem_union_left _ (transitions t asked fresh deeper)

/-- The same preparation preserves the earlier signed label or zero for
each owned use, including background occurrences. -/
theorem fringeTailSourceRequest_heldOwnedEntryPrefixes (V : PacketAtlas Tag F n b)
    (kept : HeldItemsCovered L R) (entries : HeldMainEntryPrefixes L R) (owned : HeldOwnedEntryPrefixes L R) :
    HeldOwnedEntryPrefixes (fringeTailSourceRequest V L) (fringeTailSourceRequest V R) := by
  intro j joined
  obtain ⟨labels, _, transitions⟩ := fringeTailSourceRequest_heldEntryPrefixes V kept entries j joined
  refine ⟨labels, ?_, transitions⟩
  intro u used fresh owner later
  rcases List.mem_append.mp used with listed | generated
  · exact ((owned j joined).2.1 u listed (fun old => fresh (List.mem_append_left _ old)) owner later).imp
      id (Finset.mem_union_left _)
  · exact Or.inr (fringeGeneratedUse_entering V kept entries joined generated fresh later)

/-- Reading a tail on the literal fringe request preserves the paid
finite demands of that tail at the held joins. -/
theorem fringeTailCoreOf_heldWithZeros {C : PacketCore Tag F n b} {D : PacketData C}
    (hm : 0 < m) {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D ⟨0, hm⟩ 0 g) (held : T.HeldWithZeros) :
    (fringeTailCoreOf hm T).HeldWithZeros := by
  let source := fringeTailSourceRequest T.atlas
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR main kept entries
    have announced : HeldMainEntryPrefixes L R := by
      intro j joined
      exact entries j joined (Fin.le_iff_val_le_val.mpr (Nat.zero_le _)) j (Finset.mem_singleton_self j)
    exact held.covered (rootTailRequest hm (source L)) (rootTailRequest hm (source R))
      (fringeTailSourceRequest_onlyMain T.atlas main) (fringeTailSourceRequest_heldDemandsKept T.atlas kept)
      (fun j joined _ j' single => by
        have eq := Finset.mem_singleton.mp single
        subst j'
        exact fringeTailSourceRequest_heldEntryPrefixes T.atlas kept.2 announced j joined)
  · intro L R hL hR main kept covered j joined entry owned
    let L' := { L with retainedJoins := {j} }
    have restricted := heldDemandsKept_atJoin kept joined
    have restrictOwned : HeldOwnedEntryPrefixes L' R := by
      intro j' member
      have eq := Finset.mem_singleton.mp member
      subst j'
      exact owned
    have entry' : HeldMainEntryPrefixesAt j (source L) (source R) := by
      intro j' member
      have eq := Finset.mem_singleton.mp member
      subst j'
      exact fringeTailSourceRequest_heldEntryPrefixes T.atlas restricted.2 entry j
        (Finset.mem_singleton_self j)
    exact held.entries (rootTailRequest hm (source L)) (rootTailRequest hm (source R))
      (fringeTailSourceRequest_onlyMain T.atlas main) (fringeTailSourceRequest_heldDemandsKept T.atlas kept)
      covered j joined entry' (fringeTailSourceRequest_heldOwnedEntryPrefixes T.atlas restricted.2 entry
        restrictOwned j (Finset.mem_singleton_self j))
  · intro R hR label listed earlier
    exact (Nat.not_lt_zero _ earlier).elim
  · intro R hR terminal
    obtain ⟨label, selected, last⟩ := held.terminal (source R) (rootTailRequest hm (source R)) terminal
    exact ⟨label, fringeTailSourceRequest_terminal T.atlas R selected last, last⟩
  · intro R hR u used earlier
    exact (Nat.not_lt_zero _ (Fin.lt_def.mp earlier)).elim

#print axioms fringeTailCoreOf_heldWithZeros

#print axioms fringeTailSourceRequest_heldEntryPrefixes
#print axioms fringeTailSourceRequest_heldOwnedEntryPrefixes

end Hilbert16.IndependentDerivatives
