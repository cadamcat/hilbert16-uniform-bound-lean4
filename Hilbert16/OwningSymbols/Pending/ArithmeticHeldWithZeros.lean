import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FixedZeroItems
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.Pending.NormalProductControl
import Hilbert16.IndependentDerivatives.SourceControls.ProductTail
import Hilbert16.IndependentDerivatives.SourceControls.SumTail
import Hilbert16.OwningSymbols.FiniteRequestHeld
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.ArithmeticHeldEntries
import Hilbert16.OwningSymbols.Pending.ArithmeticHeldLaws
import Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.Pending.FactorEntryPrefixNext
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.SummandMainEntries
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.Pending.TailHeldWithZerosAdapters
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # Held arithmetic preparations with the core's fixed zero items

Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:245–268,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open private heldDemandsKept_atJoin tailRequested_keepsOwnedEntryPrefixesAt OwnedEntryPrefixesAt.monoEarlier
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
open private subsetEntries factorRequest_keepsMainEntryPrefixesAt
  from Hilbert16.OwningSymbols.Pending.ArithmeticHeldLaws

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

private theorem unionReq_withZeros_refines (X Y : PacketRequest m n k b) :
    (unionReq (withZeros C X) (withZeros C Y)).Refines (withZeros C (unionReq X Y)) := by
  classical
  refine ⟨?_, subset_rfl, subset_rfl, ?_, le_rfl, fun _ => le_rfl, fun _ mem => mem,
    subset_rfl, le_rfl, le_rfl, le_rfl, Set.Subset.rfl, Set.Subset.rfl, fun _ mem => mem⟩
  · intro l mem
    simp only [unionReq, withZeros, Finset.mem_union] at mem ⊢
    tauto
  · intro u mem
    simp only [unionReq, withZeros, List.mem_append] at mem ⊢
    tauto

private theorem heldUnionWithZeros {L X R Y : PacketRequest m n k b}
    (joins : L.retainedJoins = X.retainedJoins)
    (first : HeldItemsCovered (withZeros C L) R) (second : HeldItemsCovered (withZeros C X) Y) :
    HeldItemsCovered (withZeros C (unionReq L X)) (unionReq R Y) :=
  heldItemsCovered_refine_left (unionReq_withZeros_refines L X) rfl
    (heldItemsCovered_unionReq joins first second)

private theorem entriesUnionWithZeros {j : Fin m} {L X R Y : PacketRequest m n k b}
    (first : OwnedEntryPrefixesAt j (withZeros C L) R) (second : OwnedEntryPrefixesAt j (withZeros C X) Y) :
    OwnedEntryPrefixesAt j (withZeros C (unionReq L X)) (unionReq R Y) :=
  OwnedEntryPrefixesAt.monoEarlier (unionReq_keepsOwnedEntryPrefixesAt first second)
    (unionReq_withZeros_refines L X)

private theorem arithmeticCovered {L R X Y U V : PacketRequest m n k b}
    (ρ : Space p.val) (kept : WordsItemsKept L R)
    (joinsX : X.retainedJoins = L.retainedJoins) (joinsY : Y.retainedJoins = L.retainedJoins)
    (first : HeldItemsCovered (withZeros C X) U) (second : HeldItemsCovered (withZeros C Y) V) :
    HeldItemsCovered (withZeros C (unionReq (unionReq (tailRequested p ρ L) X) Y))
      (unionReq (unionReq (tailRequested p ρ R) U) V) := by
  classical
  have root : HeldItemsCovered (withZeros C (tailRequested p ρ L)) (tailRequested p ρ R) :=
    heldItemsCovered_refine_left (withZeros_refines C _) rfl (tailRequested_heldDemandsKept p ρ kept).2
  have allJoins : (unionReq (tailRequested p ρ L) X).retainedJoins = Y.retainedJoins := by
    change L.retainedJoins ∪ X.retainedJoins = Y.retainedJoins
    rw [joinsX, joinsY, Finset.union_self]
  exact heldUnionWithZeros allJoins (heldUnionWithZeros joinsX.symm root first) second

private theorem arithmeticEntries {j : Fin m} {L R X Y U V : PacketRequest m n k b}
    (ρ : Space p.val) (input : OwnedEntryPrefixesAt j L R)
    (first : OwnedEntryPrefixesAt j (withZeros C X) U) (second : OwnedEntryPrefixesAt j (withZeros C Y) V) :
    OwnedEntryPrefixesAt j (withZeros C (unionReq (unionReq (tailRequested p ρ L) X) Y))
      (unionReq (unionReq (tailRequested p ρ R) U) V) :=
  entriesUnionWithZeros (entriesUnionWithZeros
    (OwnedEntryPrefixesAt.monoEarlier (tailRequested_keepsOwnedEntryPrefixesAt p ρ input) (withZeros_refines C _))
    first) second

private theorem arithmeticEarlierLabels {R X Y : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (first : ∀ l ∈ X.labels, l.2.1.val < p.val → l ∈ fixedZeroLabels m)
    (second : ∀ l ∈ Y.labels, l.2.1.val < p.val → l ∈ fixedZeroLabels m)
    (l : Bool × PacketLabel m) (mem : l ∈ (unionReq (unionReq (tailRequested p π R) X) Y).labels)
    (earlier : l.2.1.val < p.val) : l ∈ fixedZeroLabels m := by
  classical
  rcases Finset.mem_union.mp mem with rootOrFirst | right
  · rcases Finset.mem_union.mp rootOrFirst with root | left
    · exact (not_lt_of_ge (tailRequested_labelsAtOrAfter hR l root) earlier).elim
    · exact first l left earlier
  · exact second l right earlier

private theorem arithmeticEarlierUses {R X Y U V : PacketRequest m n k b}
    (firstOrigin : EarlierUsesFrom p R X) (secondOrigin : EarlierUsesFrom p R Y)
    (first : ∀ u ∈ U.domainUses, u.owner < p → u ∈ fixedZeroUses C ∨
      ∃ v ∈ X.domainUses, v.owner = u.owner ∧ v.region = u.region)
    (second : ∀ u ∈ V.domainUses, u.owner < p → u ∈ fixedZeroUses C ∨
      ∃ v ∈ Y.domainUses, v.owner = u.owner ∧ v.region = u.region)
    (u : PacketDomainUse m) (mem : u ∈ (unionReq (unionReq (tailRequested p π R) U) V).domainUses)
    (earlier : u.owner < p) :
    u ∈ fixedZeroUses C ∨ ∃ v ∈ R.domainUses, v.owner = u.owner ∧ v.region = u.region := by
  have transport {S : PacketRequest m n k b} (origin : EarlierUsesFrom p R S)
      (witness : ∃ v ∈ S.domainUses, v.owner = u.owner ∧ v.region = u.region) :
      ∃ w ∈ R.domainUses, w.owner = u.owner ∧ w.region = u.region := by
    obtain ⟨v, paid, owner, region⟩ := witness
    obtain ⟨w, original, oldOwner, oldRegion⟩ := origin v paid (owner.symm ▸ earlier)
    exact ⟨w, original, oldOwner.trans owner, oldRegion.trans region⟩
  rcases List.mem_append.mp mem with rootOrFirst | right
  · rcases List.mem_append.mp rootOrFirst with root | left
    · exact Or.inr ⟨u, root, rfl, rfl⟩
    · exact (first u left earlier).imp id (transport firstOrigin)
  · exact (second u right earlier).imp id (transport secondOrigin)

theorem sumTailCoreOf_heldWithZeros (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (first : T₁.HeldWithZeros) (second : T₂.HeldWithZeros) : (sumTailCoreOf T₁ T₂).HeldWithZeros := by
  let S := summandSpec (p := p) (π := π) T₁.atlas T₂.atlas
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR onlyMain kept announced
    have mapped := summandRequest_heldDemandsKept T₁.atlas T₂.atlas kept
    have main := summandRequest_onlyMainUses T₁.atlas T₂.atlas onlyMain
    have entries := fun j join depth => summandRequest_keepsMainEntryPrefixesAt T₁.atlas T₂.atlas
      join kept.2 (announced j join depth)
    let earlier := summandRequest T₁.atlas T₂.atlas L
    obtain ⟨labels, uses, normalizations, transitions, earlierTransitions⟩ := arithmeticCovered π kept
      (T₁.demand_loose earlier (S.tail L hL)).retainedJoins
      (T₂.demand_loose earlier (S.tail L hL)).retainedJoins
      (first.covered (S.tail L hL) (S.tail R hR) main mapped entries)
      (second.covered (S.tail L hL) (S.tail R hR) main mapped entries)
    exact ⟨labels, uses, normalizations, transitions, earlierTransitions⟩
  · intro L R hL hR onlyMain kept _ j joined announced input
    have mapped := summandRequest_heldDemandsKept T₁.atlas T₂.atlas kept
    have main := summandRequest_onlyMainUses T₁.atlas T₂.atlas onlyMain
    have entries := summandRequest_keepsMainEntryPrefixesAt T₁.atlas T₂.atlas joined kept.2 announced
    have owned := summandRequest_keepsOwnedEntryPrefixes T₁.atlas T₂.atlas
      (heldDemandsKept_atJoin kept joined).2 (subsetEntries input) j (Finset.mem_singleton_self j)
    exact arithmeticEntries π input
      (first.entriesAt (S.tail L hL) (S.tail R hR) main mapped joined entries owned)
      (second.entriesAt (S.tail L hL) (S.tail R hR) main mapped joined entries owned)
  · intro R hR
    exact arithmeticEarlierLabels hR (first.earlierLabels _ (S.tail R hR)) (second.earlierLabels _ (S.tail R hR))
  · intro R hR
    exact sumLeafDemand_terminalLabelsFrom T₁ T₂ R hR (first.terminal _ (S.tail R hR)) (second.terminal _ (S.tail R hR))
  · intro R hR
    have origin := summandRequest_earlierUsesFrom T₁.atlas T₂.atlas hR
    exact arithmeticEarlierUses (π := π) origin origin (first.earlierUses _ (S.tail R hR))
      (second.earlierUses _ (S.tail R hR))

private theorem normalProductTailCoreOf_heldWithZeros (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h) (n₁ : NormalAtlas p π T₁.atlas) (n₂ : NormalAtlas p π' T₂.atlas)
    (nonneg₁ : ∀ l, 0 ≤ π l) (nonneg₂ : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ n₁ n₂) (first : T₁.HeldWithZeros) (second : T₂.HeldWithZeros) :
    (normalProductTailCoreOf T₁ T₂ n₁ n₂ nonneg₁ nonneg₂ control).HeldWithZeros := by
  let S := factorSpec n₁ n₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR onlyMain kept announced
    have mapped := fun left => factorRequest_heldDemandsKept T₁.atlas T₂.atlas left kept
    have main := fun left => factorRequest_onlyMainUses T₁.atlas T₂.atlas left onlyMain
    have entries := fun left j join depth => factorRequest_keepsMainEntryPrefixesAt T₁.atlas T₂.atlas left
      join kept (announced j join depth)
    let earlier := fun left => factorRequest T₁.atlas T₂.atlas left L
    obtain ⟨labels, uses, normalizations, transitions, earlierTransitions⟩ := arithmeticCovered (π + π') kept
      (T₁.demand_loose (earlier true) (S.tail true L hL)).retainedJoins
      (T₂.demand_loose (earlier false) (S.tail false L hL)).retainedJoins
      (first.covered (S.tail true L hL) (S.tail true R hR) (main true) (mapped true) (entries true))
      (second.covered (S.tail false L hL) (S.tail false R hR) (main false) (mapped false) (entries false))
    exact ⟨labels, uses, normalizations, transitions, earlierTransitions⟩
  · intro L R hL hR onlyMain kept _ j joined announced input
    have mapped := fun left => factorRequest_heldDemandsKept T₁.atlas T₂.atlas left kept
    have main := fun left => factorRequest_onlyMainUses T₁.atlas T₂.atlas left onlyMain
    have entries := fun left => factorRequest_keepsMainEntryPrefixesAt T₁.atlas T₂.atlas left joined kept announced
    have owned := fun left => factorRequest_keepsOwnedEntryPrefixes T₁.atlas T₂.atlas left
      (heldDemandsKept_atJoin kept joined).2 announced onlyMain j (Finset.mem_singleton_self j)
    exact arithmeticEntries (π + π') input
      (first.entriesAt (S.tail true L hL) (S.tail true R hR) (main true) (mapped true) joined (entries true) (owned true))
      (second.entriesAt (S.tail false L hL) (S.tail false R hR) (main false) (mapped false) joined (entries false) (owned false))
  · intro R hR
    exact arithmeticEarlierLabels hR (first.earlierLabels _ (S.tail true R hR)) (second.earlierLabels _ (S.tail false R hR))
  · intro R hR
    exact productLeafDemand_terminalLabelsFrom T₁ T₂ n₁ n₂ R hR
      (first.terminal _ (S.tail true R hR)) (second.terminal _ (S.tail false R hR))
  · intro R hR
    exact arithmeticEarlierUses (π := π + π')
      (factorRequest_earlierUsesFrom T₁.atlas T₂.atlas true hR)
      (factorRequest_earlierUsesFrom T₁.atlas T₂.atlas false hR)
      (first.earlierUses _ (S.tail true R hR)) (second.earlierUses _ (S.tail false R hR))

private theorem normalTailCoreOf_heldWithZeros (T : PacketTailCore C D p π g) (laws : T.HeldWithZeros) :
    (normalTailCoreOf T).HeldWithZeros :=
  ⟨laws.covered, laws.entries, laws.earlierLabels, laws.terminal, laws.earlierUses⟩

theorem productTailCoreOf_heldWithZeros (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h) (nonneg₁ : ∀ l, 0 ≤ π l) (nonneg₂ : ∀ l, 0 ≤ π' l)
    (control : TailProductControl T₁ T₂) (first : T₁.HeldWithZeros) (second : T₂.HeldWithZeros) :
    (productTailCoreOf T₁ T₂ nonneg₁ nonneg₂ control).HeldWithZeros :=
  normalProductTailCoreOf_heldWithZeros (normalTailCoreOf T₁) (normalTailCoreOf T₂)
    (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1 nonneg₁ nonneg₂ control
    (normalTailCoreOf_heldWithZeros T₁ first) (normalTailCoreOf_heldWithZeros T₂ second)

#print axioms sumTailCoreOf_heldWithZeros
#print axioms productTailCoreOf_heldWithZeros

end Hilbert16.OwningSymbols
