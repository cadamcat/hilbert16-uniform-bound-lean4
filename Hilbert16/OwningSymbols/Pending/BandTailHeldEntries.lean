import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.Pending.BandCoverageOfOrigins
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.Pending.ChildRequestHeld
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
/-! # Held preparation laws of the coefficient tails of a band

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private childDemand childReq_isPrefix from Hilbert16.OwningSymbols.Pending.BandTailCore
open private heldDemandsKept_atJoin
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p i : Fin m}
  {ρ : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}

/-- Preparation laws for finite requests supplying main occurrences to the
arithmetic and band constructors. Earlier joins of a child do not select
that child's own coefficients. -/
structure PacketTailCore.HeldRequestLaws (T : PacketTailCore C D p ρ g) : Prop where
  covered : ∀ {L R} (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R),
    (∀ u ∈ R.domainUses, u.backgroundNode = none) → WordsItemsKept L R →
    (∀ j ∈ L.retainedJoins, p ≤ j → HeldMainEntryPrefixesAt j L R) →
    HeldItemsCovered (T.demand L hL) (T.demand R hR)
  entries : ∀ {L R} (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R),
    (∀ u ∈ R.domainUses, u.backgroundNode = none) → WordsItemsKept L R →
    HeldItemsCovered (T.demand L hL) (T.demand R hR) →
    ∀ j ∈ L.retainedJoins, HeldMainEntryPrefixesAt j L R → OwnedEntryPrefixesAt j L R →
      OwnedEntryPrefixesAt j (T.demand L hL) (T.demand R hR)
  labels : ∀ R (hR : PrefixTailRequest p ρ R), LabelsAtOrAfter p (T.demand R hR)
  terminal : ∀ R (hR : PrefixTailRequest p ρ R), TerminalLabelsFrom R (T.demand R hR)
  earlierUses : ∀ R (hR : PrefixTailRequest p ρ R), EarlierUsesFrom p R (T.demand R hR)

variable {hi : i.val + 1 < m} {π : Space i.val} {BD : BandData C D i hi π g}

private theorem OwnedEntryPrefixesAt.sameEarlier {j : Fin m} {L L' R : PacketRequest m n k b}
    (shape : L.SameGrowthShape L') (h : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j L' R := by
  obtain ⟨labels, uses, transitions, _⟩ := shape
  unfold OwnedEntryPrefixesAt at h ⊢
  simpa only [labels, uses, transitions] using h

/-- To read entering items at one join, it suffices to retain that join
while proving coverage. The preparation keeps the same finite item shape. -/
theorem PacketTailCore.HeldRequestLaws.entriesAt {T : PacketTailCore C D p ρ g}
    (laws : T.HeldRequestLaws) {L R : PacketRequest m n k b}
    (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R)
    (onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none) (kept : WordsItemsKept L R)
    {j : Fin m} (joined : j ∈ L.retainedJoins) (main : HeldMainEntryPrefixesAt j L R)
    (input : OwnedEntryPrefixesAt j L R) :
    OwnedEntryPrefixesAt j (T.demand L hL) (T.demand R hR) := by
  let left := { L with retainedJoins := {j} }
  have leftPrefix : PrefixTailRequest p ρ left := hL
  have single : j ∈ left.retainedJoins := Finset.mem_singleton_self j
  have leftKept : WordsItemsKept left R := heldDemandsKept_atJoin kept joined
  have covered := laws.covered leftPrefix hR onlyMain leftKept (fun k member _ => by
    have eq : k = j := Finset.mem_singleton.mp member
    subst k
    exact main)
  have entry := laws.entries leftPrefix hR onlyMain leftKept covered j single main input
  exact OwnedEntryPrefixesAt.sameEarlier
    (T.demand_sameShape left L leftPrefix hL ⟨rfl, rfl, rfl, rfl⟩) entry

/-- A request with no domain uses needs no signed label for a main
occurrence on input. The prepared request supplies both held laws. -/
theorem PacketTailCore.HeldRequestLaws.of_emptyUses {T : PacketTailCore C D p ρ g}
    (laws : T.HeldRequestLaws) {L R : PacketRequest m n k b}
    (hL : PrefixTailRequest p ρ L) (hR : PrefixTailRequest p ρ R)
    (empty : R.domainUses = []) (kept : WordsItemsKept L R)
    (input : HeldOwnedEntryPrefixes L R) :
    HeldItemsCovered (T.demand L hL) (T.demand R hR) ∧
      HeldOwnedEntryPrefixes (T.demand L hL) (T.demand R hR) := by
  have noUse (u : PacketDomainUse m) (used : u ∈ R.domainUses) : False :=
    List.not_mem_nil (empty ▸ used)
  have onlyMain : ∀ u ∈ R.domainUses, u.backgroundNode = none :=
    fun u used => (noUse u used).elim
  have mainAt (j : Fin m) (joined : j ∈ L.retainedJoins) : HeldMainEntryPrefixesAt j L R := by
    intro i selected
    have eq : i = j := Finset.mem_singleton.mp selected
    subst i
    exact ⟨(input j joined).1, fun u used _ _ _ => (noUse u used).elim, (input j joined).2.2⟩
  have covered := laws.covered hL hR onlyMain kept (fun j joined _ => mainAt j joined)
  refine ⟨covered, ?_⟩
  intro j joined
  have earlier : j ∈ L.retainedJoins := (T.demand_loose L hL).retainedJoins ▸ joined
  exact laws.entries hL hR onlyMain kept covered j earlier (mainAt j earlier) (input j earlier)

/-- The root and finite child preparations supply both held-demand laws
of the grafted tail. -/
theorem bandTailCoreOf_heldRequestLaws (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (parent : BandParentEntries RE)
    (rootCovered : ∀ {L R} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R),
      WordsItemsKept L R → HeldItemsCovered (RE.demand L hL) (RE.demand R hR))
    (rootEntries : ∀ {L R} (hL : PrefixTailRequest i π L) (hR : PrefixTailRequest i π R),
      HeldItemsCovered L R → ∀ j ∈ L.retainedJoins, OwnedEntryPrefixesAt j L R →
      OwnedEntryPrefixesAt j (RE.demand L hL) (RE.demand R hR))
    (rootUses : ∀ R (hR : PrefixTailRequest i π R), EarlierUsesFrom i R (RE.demand R hR))
    (children : ∀ a, (BD.tail a).HeldRequestLaws) : (bandTailCoreOf BA RE).HeldRequestLaws := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR _ kept announced
    apply bandDemand_heldItemsCovered_of_origin_keys BA RE hL hR kept.2
    · intro j joined within a active
      let old := { L with retainedJoins := {j} }
      have single : j ∈ old.retainedJoins := Finset.mem_singleton_self j
      exact bandChildKeys_kept (L := old) single within (heldDemandsKept_atJoin kept joined).2
        (announced j joined within) active
    · exact rootCovered hL hR kept
    · intro a _ _
      apply (children a).covered (childReq_isPrefix i hi π a L) (childReq_isPrefix i hi π a R)
        (childReq_onlyMainUses i π a R) (childReq_heldDemandsKept i π a kept)
      intro j joined within
      have above : i ≤ j := le_trans (Fin.le_iff_val_le_val.mpr (Nat.le_succ i.val)) within
      exact childReq_keepsMainEntryPrefixesAt i j π a above (announced j joined above)
    · intro a _ _
      exact ⟨(children a).labels _ (childReq_isPrefix i hi π a R),
        (children a).terminal _ (childReq_isPrefix i hi π a R),
        (children a).earlierUses _ (childReq_isPrefix i hi π a R)⟩
  · intro L R hL hR _ kept covered j joined main input
    refine bandDemand_keepsOwnedEntryPrefixesAt BA RE parent hL hR kept joined main input
      (rootEntries hL hR kept.2 j joined input) ?_ covered
    intro a _ _ before restricted
    exact (children a).entriesAt (childReq_isPrefix i hi π a L) (childReq_isPrefix i hi π a R)
      (childReq_onlyMainUses i π a R) (childReq_heldDemandsKept i π a kept) joined
      (childReq_keepsMainEntryPrefixesAt i j π a before main) restricted
  · intro R hR
    exact bandDemand_labelsAtOrAfter BA RE hR (fun a _ =>
      (children a).labels _ (childReq_isPrefix i hi π a R))
  · intro R hR
    exact bandDemand_terminalLabelsFrom BA RE R hR (fun a _ =>
      (children a).terminal _ (childReq_isPrefix i hi π a R))
  · intro R hR
    exact bandDemand_earlierUsesFrom BA RE R hR (rootUses R hR) (fun a _ =>
      (children a).earlierUses _ (childReq_isPrefix i hi π a R))

#print axioms bandTailCoreOf_heldRequestLaws
#print axioms PacketTailCore.HeldRequestLaws.of_emptyUses

end Hilbert16.OwningSymbols
