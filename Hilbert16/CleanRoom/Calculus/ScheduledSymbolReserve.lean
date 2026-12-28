import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.NodeDemands
import Hilbert16.CleanRoom.Calculus.RawReadings
import Hilbert16.CleanRoom.Calculus.ScheduledEntryRestriction
import Hilbert16.CleanRoom.Calculus.ScheduledRawAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolParent
import Hilbert16.CleanRoom.Calculus.ScheduledSymbolParentEntry
import Hilbert16.CleanRoom.Calculus.ScheduledZeroEntries
import Hilbert16.CleanRoom.Calculus.SolvedAnswers
import Hilbert16.CleanRoom.Calculus.SolvedMemberAsks
import Hilbert16.CleanRoom.Calculus.SolvedTailRequests
import Hilbert16.CleanRoom.OwningArrays
import Hilbert16.ExponentialMonomial.DisplayedItems
/-! # The finite reservations for the retained symbol demands

A listed label pays the symbols at its own depth. The fixed demand
at the owning roots is also reserved with its earlier prefixes.
These reservations only need labels and uses, since the parent
requests contain no transitions.
Source: `03-separation.tex:132–147,191–205,1207–1255`,
`04-calculus.tex:95–109,356–402,1010–1075`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m q n k v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  (symbols : OwningDerivativeSymbols S.context) (C : PacketCore Tag F (n + q) (Fin.append b u))
  (clean : Bool) (T : Finset (OldItem m q)) (r : ℕ)

local notation "Idx" => Fin m × Fin q × Bool
local notation "Request" => PacketRequest m (n + q) k (Fin.append b u)

def symbolParentDemand (a : Idx) : Request :=
  (symbols a.1 (unknownDerivativeSlot n k a.2.1 a.2.2)).demand
    (symbolParentRequest symbols C clean T r a.1 a.2.1 a.2.2)
    (symbolParent_tail symbols C clean T r a.1 a.2.1 a.2.2)

theorem symbolParentDemand_free (a : Idx) :
    (symbolParentDemand symbols C clean T r a).transitions = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun t mem => ?_
  have h := symbolParent_tail symbols C clean T r a.1 a.2.1 a.2.2
  obtain ⟨y, empty, _⟩ :=
    (symbols a.1 (unknownDerivativeSlot n k a.2.1 a.2.2)).demand_transitions _ _ h h t mem
  exact List.not_mem_nil empty

theorem symbolParentDemand_before (a : Idx) (le : r ≤ a.1.val) :
    symbolParentDemand symbols C clean T r a = symbolParentDemand symbols C clean ∅ 0 a := by
  have eq : symbolParentRequest symbols C clean T r a.1 a.2.1 a.2.2 =
      symbolParentRequest symbols C clean ∅ 0 a.1 a.2.1 a.2.2 := by
    unfold symbolParentRequest
    rw [max_eq_right le, max_eq_right (Nat.zero_le _), symbolParentLabels, dif_neg (fun h => (not_lt_of_ge le) h.1),
      symbolParentLabels, dif_neg (fun h => (Nat.not_lt_zero _) h.1)]
  unfold symbolParentDemand
  exact congrArg (fun z : {z : Request // TailRequest a.1 z} =>
    (symbols a.1 (unknownDerivativeSlot n k a.2.1 a.2.2)).demand z.val z.property)
    (Subtype.ext eq : (⟨_, symbolParent_tail symbols C clean T r a.1 a.2.1 a.2.2⟩ : {z : Request // TailRequest a.1 z}) =
      ⟨_, symbolParent_tail symbols C clean ∅ 0 a.1 a.2.1 a.2.2⟩)

open Classical in
def symbolParentSet : ItemSet m where
  labels := Finset.univ.biUnion fun a => (symbolParentDemand symbols C clean T r a).labels
  uses := (Finset.univ : Finset (Idx)).toList.flatMap fun a => (symbolParentDemand symbols C clean T r a).domainUses
  transitions := []

/-- The displayed coefficient at a fresh child can read the zero
prefixes before its own band. Include both signs and the corresponding
main and background uses, independently of the child. -/
def symbolZeroUses {N : ℕ} {c : Space N} (K : PacketCore Tag F N c) : List (PacketDomainUse m) :=
  ExponentialMonomial.zeroPrefixUses m ++
    ((List.finRange m).flatMap fun l => (List.finRange m).flatMap fun j =>
      [true, false].map fun sign => ⟨sign, ⟨j.castSucc, 0⟩, some l, j, .band⟩) ++
    ((List.finRange m).flatMap fun l => [true, false].map fun sign =>
      ⟨sign, PacketLabel.leaf m 0, some l, K.firstBand, .band⟩)

def withSymbolZeros {N : ℕ} {c : Space N} (K : PacketCore Tag F N c)
    (L : PacketRequest m N k c) : PacketRequest m N k c :=
  { withZeroLabels L with domainUses := L.domainUses ++ symbolZeroUses K }

theorem mem_symbolZeroUses {N : ℕ} {c : Space N} (K : PacketCore Tag F N c) (u : PacketDomainUse m) :
    u ∈ symbolZeroUses K ↔ u ∈ ExponentialMonomial.zeroPrefixUses m ∨
      (∃ (l j : Fin m) (sign : Bool), (⟨sign, ⟨j.castSucc, 0⟩, some l, j, .band⟩ : PacketDomainUse m) = u) ∨
      ∃ (l : Fin m) (sign : Bool), (⟨sign, PacketLabel.leaf m 0, some l, K.firstBand, .band⟩ : PacketDomainUse m) = u := by
  have both (sign : Bool) : sign ∈ [true, false] := by cases sign <;> simp
  simp only [symbolZeroUses, List.mem_append, List.mem_flatMap, List.mem_finRange, List.mem_map, both, true_and,
    or_assoc]

open Classical in
def symbolRootSet : ItemSet m :=
  let fixed := symbolParentSet symbols C clean ∅ 0
  let labels := fixed.labels ∪ zeroLabels m
  { fixed with
    labels := labels ∪ prefixClosure labels
    uses := fixed.uses ++ symbolZeroUses S.context }

variable {symbols C clean T r}

theorem symbol_reserve {N : ℕ} {c : Space N} {Q : PacketRequest m N k c}
    (root : (symbolRootSet symbols C clean).In Q) (held : (symbolParentSet symbols C clean T r).In Q)
    (a : Idx) :
    EarlierReserve (withSymbolZeros S.context (symbolParentDemand symbols C clean T r a)) Q r (max r a.1.val) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l mem
    rcases Finset.mem_union.mp mem with given | zero
    · exact held.labels (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, given⟩)
    · exact root.labels (Finset.mem_union_left _ (Finset.mem_union_right _ zero))
  · intro w mem
    rcases List.mem_append.mp mem with given | zero
    · exact held.uses w (List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ _), given⟩)
    · exact root.uses w (List.mem_append_right _ zero)
  · intro t mem
    change t ∈ (symbolParentDemand symbols C clean T r a).transitions at mem
    rw [symbolParentDemand_free] at mem
    exact (List.not_mem_nil mem).elim
  · intro lt
    rw [symbolParentDemand_before symbols C clean T r a (by omega)]
    refine Finset.Subset.trans ?_ root.labels
    refine Finset.Subset.trans ?_ Finset.subset_union_right
    refine Finset.biUnion_subset_biUnion_of_subset_left _ ?_
    intro l mem
    rcases Finset.mem_union.mp mem with given | zero
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, given⟩)
    · exact Finset.mem_union_right _ zero

#print axioms mem_symbolZeroUses
#print axioms symbolParentDemand_free
#print axioms symbolParentDemand_before
#print axioms symbol_reserve

end Hilbert16.CleanRoom.Series
