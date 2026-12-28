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
import Hilbert16.OwningSymbols.AncestorsAnnounced
import Hilbert16.OwningSymbols.ChildAncestorProjectionCheck
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandHeld
import Hilbert16.OwningSymbols.Pending.ArithmeticHeldEntries
import Hilbert16.OwningSymbols.Pending.ArithmeticOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandHeldRead
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.Pending.BandTailHeldEntries
import Hilbert16.OwningSymbols.Pending.BandTerminalOrigins
import Hilbert16.OwningSymbols.Pending.BandUseOrigins
import Hilbert16.OwningSymbols.Pending.FactorEntryPrefixNext
import Hilbert16.OwningSymbols.Pending.FactorRequests
import Hilbert16.OwningSymbols.Pending.SummandMainEntries
import Hilbert16.OwningSymbols.Pending.SummandRequests
import Hilbert16.OwningSymbols.Pending.TailNormal
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.TailDemandWords
import Hilbert16.OwningSymbols.Tails
import Hilbert16.OwningSymbols.WordsItemsKept
import Hilbert16.PacketCalculus.ArithmeticCore
/-! # Held preparation laws of literal sums and products

Source: 03-separation.tex:91–112,132–147 and 04-calculus.tex:245–268,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.IndependentDerivatives
open private heldDemandsKept_atJoin tailRequested_keepsOwnedEntryPrefixesAt
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

private theorem PacketTailCore.wordsKept (T : PacketTailCore C D p π g)
    (reads : TailDemandReadsWords T) {L R : PacketRequest m n k b}
    (hL : PrefixTailRequest p π L) (hR : PrefixTailRequest p π R)
    (kept : WordsKept L R) : WordsKept (T.demand L hL) (T.demand R hR) := by
  intro joined
  exact reads hR hL (kept ((T.demand_loose L hL).retainedJoins ▸ joined))

private theorem subsetEntries {j : Fin m} {L R : PacketRequest m n k b}
    (input : OwnedEntryPrefixesAt j L R) :
    HeldOwnedEntryPrefixes { L with retainedJoins := {j} } R := by
  intro i joined
  have eq : i = j := Finset.mem_singleton.mp joined
  subst i
  exact input

theorem sumTailCoreOf_heldRequestLaws (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π h) (first : T₁.HeldRequestLaws) (second : T₂.HeldRequestLaws)
    (words₁ : TailDemandReadsWords T₁) (words₂ : TailDemandReadsWords T₂) :
    (sumTailCoreOf T₁ T₂).HeldRequestLaws := by
  let S := summandSpec (p := p) (π := π) T₁.atlas T₂.atlas
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR onlyMain kept announced
    have mapped := summandRequest_heldDemandsKept T₁.atlas T₂.atlas kept
    have main := summandRequest_onlyMainUses T₁.atlas T₂.atlas onlyMain
    have entries := fun j join depth => summandRequest_keepsMainEntryPrefixesAt T₁.atlas T₂.atlas
      join kept.2 (announced j join depth)
    have left := first.covered (S.tail L hL) (S.tail R hR) main mapped entries
    have right := second.covered (S.tail L hL) (S.tail R hR) main mapped entries
    exact (sumLeafDemand_heldDemandsKept T₁ T₂ hL hR kept
      ⟨T₁.wordsKept words₁ (S.tail L hL) (S.tail R hR) mapped.1, left⟩
      ⟨T₂.wordsKept words₂ (S.tail L hL) (S.tail R hR) mapped.1, right⟩).2
  · intro L R hL hR onlyMain kept _ j joined announced input
    have mapped := summandRequest_heldDemandsKept T₁.atlas T₂.atlas kept
    have main := summandRequest_onlyMainUses T₁.atlas T₂.atlas onlyMain
    have entries := summandRequest_keepsMainEntryPrefixesAt T₁.atlas T₂.atlas joined kept.2 announced
    have owned := summandRequest_keepsOwnedEntryPrefixes T₁.atlas T₂.atlas
      (heldDemandsKept_atJoin kept joined).2 (subsetEntries input) j (Finset.mem_singleton_self j)
    have left := first.entriesAt (S.tail L hL) (S.tail R hR) main mapped joined entries owned
    have right := second.entriesAt (S.tail L hL) (S.tail R hR) main mapped joined entries owned
    have all := unionReq_keepsOwnedEntryPrefixesAt
      (unionReq_keepsOwnedEntryPrefixesAt (tailRequested_keepsOwnedEntryPrefixesAt p π input) left) right
    exact ⟨all.1, all.2.1, all.2.2⟩
  · intro R hR
    exact sumLeafDemand_labelsAtOrAfter T₁ T₂ hR (first.labels _ (S.tail R hR)) (second.labels _ (S.tail R hR))
  · intro R hR
    exact sumLeafDemand_terminalLabelsFrom T₁ T₂ R hR
      (first.terminal _ (S.tail R hR)) (second.terminal _ (S.tail R hR))
  · intro R hR
    exact sumLeafDemand_earlierUsesFrom T₁ T₂ hR (first.earlierUses _ (S.tail R hR))
      (second.earlierUses _ (S.tail R hR))

private theorem factorRequest_keepsMainEntryPrefixesAt (V₁ V₂ : PacketAtlas Tag F n b) (side : Bool)
    {L R : PacketRequest m n k b} {j : Fin m} (join : j ∈ L.retainedJoins)
    (kept : WordsItemsKept L R) (announced : HeldMainEntryPrefixesAt j L R) :
    HeldMainEntryPrefixesAt j (factorRequest V₁ V₂ side L) (factorRequest V₁ V₂ side R) :=
  factorRequest_keepsHeldEntryPrefixes V₁ V₂ side (heldDemandsKept_atJoin kept join).2 announced

private theorem normalProductTailCoreOf_heldRequestLaws (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h) (n₁ : NormalAtlas p π T₁.atlas) (n₂ : NormalAtlas p π' T₂.atlas)
    (nonneg₁ : ∀ l, 0 ≤ π l) (nonneg₂ : ∀ l, 0 ≤ π' l)
    (control : NormalProductControl T₁ T₂ n₁ n₂)
    (first : T₁.HeldRequestLaws) (second : T₂.HeldRequestLaws)
    (words₁ : TailDemandReadsWords T₁) (words₂ : TailDemandReadsWords T₂) :
    (normalProductTailCoreOf T₁ T₂ n₁ n₂ nonneg₁ nonneg₂ control).HeldRequestLaws := by
  let S := factorSpec n₁ n₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro L R hL hR onlyMain kept announced
    have mapped := fun left => factorRequest_heldDemandsKept T₁.atlas T₂.atlas left kept
    have main := fun left => factorRequest_onlyMainUses T₁.atlas T₂.atlas left onlyMain
    have entries := fun left j join depth => factorRequest_keepsMainEntryPrefixesAt T₁.atlas T₂.atlas left
      join kept (announced j join depth)
    have left := first.covered (S.tail true L hL) (S.tail true R hR) (main true) (mapped true) (entries true)
    have right := second.covered (S.tail false L hL) (S.tail false R hR) (main false) (mapped false) (entries false)
    exact (productLeafDemand_heldDemandsKept T₁ T₂ n₁ n₂ hL hR kept
      ⟨T₁.wordsKept words₁ (S.tail true L hL) (S.tail true R hR) (mapped true).1, left⟩
      ⟨T₂.wordsKept words₂ (S.tail false L hL) (S.tail false R hR) (mapped false).1, right⟩).2
  · intro L R hL hR onlyMain kept _ j joined announced input
    have mapped := fun left => factorRequest_heldDemandsKept T₁.atlas T₂.atlas left kept
    have main := fun left => factorRequest_onlyMainUses T₁.atlas T₂.atlas left onlyMain
    have entries := fun left => factorRequest_keepsMainEntryPrefixesAt T₁.atlas T₂.atlas left joined kept announced
    have owned := fun left => factorRequest_keepsOwnedEntryPrefixes T₁.atlas T₂.atlas left
      (heldDemandsKept_atJoin kept joined).2 announced onlyMain j (Finset.mem_singleton_self j)
    have left := first.entriesAt (S.tail true L hL) (S.tail true R hR) (main true)
      (mapped true) joined (entries true) (owned true)
    have right := second.entriesAt (S.tail false L hL) (S.tail false R hR) (main false)
      (mapped false) joined (entries false) (owned false)
    have all := unionReq_keepsOwnedEntryPrefixesAt
      (unionReq_keepsOwnedEntryPrefixesAt (tailRequested_keepsOwnedEntryPrefixesAt p (π + π') input) left) right
    exact ⟨all.1, all.2.1, all.2.2⟩
  · intro R hR
    exact productLeafDemand_labelsAtOrAfter T₁ T₂ n₁ n₂ hR
      (first.labels _ (S.tail true R hR)) (second.labels _ (S.tail false R hR))
  · intro R hR
    exact productLeafDemand_terminalLabelsFrom T₁ T₂ n₁ n₂ R hR
      (first.terminal _ (S.tail true R hR)) (second.terminal _ (S.tail false R hR))
  · intro R hR
    exact productLeafDemand_earlierUsesFrom T₁ T₂ n₁ n₂ hR
      (first.earlierUses _ (S.tail true R hR)) (second.earlierUses _ (S.tail false R hR))

private theorem normalTailCoreOf_heldRequestLaws (T : PacketTailCore C D p π g)
    (laws : T.HeldRequestLaws) : (normalTailCoreOf T).HeldRequestLaws :=
  ⟨laws.covered, laws.entries, laws.labels, laws.terminal, laws.earlierUses⟩

theorem productTailCoreOf_heldRequestLaws (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h) (nonneg₁ : ∀ l, 0 ≤ π l) (nonneg₂ : ∀ l, 0 ≤ π' l)
    (control : TailProductControl T₁ T₂)
    (first : T₁.HeldRequestLaws) (second : T₂.HeldRequestLaws)
    (words₁ : TailDemandReadsWords T₁) (words₂ : TailDemandReadsWords T₂) :
    (productTailCoreOf T₁ T₂ nonneg₁ nonneg₂ control).HeldRequestLaws :=
  normalProductTailCoreOf_heldRequestLaws (normalTailCoreOf T₁) (normalTailCoreOf T₂)
    (normalTailCoreOf_spec T₁).2.1 (normalTailCoreOf_spec T₂).2.1 nonneg₁ nonneg₂ control
    (normalTailCoreOf_heldRequestLaws T₁ first) (normalTailCoreOf_heldRequestLaws T₂ second) words₁ words₂

#print axioms sumTailCoreOf_heldRequestLaws
#print axioms productTailCoreOf_heldRequestLaws

end Hilbert16.OwningSymbols
