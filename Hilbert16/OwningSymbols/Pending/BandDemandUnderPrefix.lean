import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.ChildRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # Prefixes of a band demand and its selected child demands

Source: 03-separation.tex:132–147 and 04-calculus.tex:280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint
open private childDemand demandParts childReq_isPrefix joinReqs_mem_labels joinReqs_mem_uses
  joinReqs_mem_transitions from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i j : Fin m} {hi : i.val + 1 < m}
  {π : Space i.val} {μ : Space j.val} {g : Bool → LiftedFunction Tag (n + k)}
  {BD : BandData C D i hi π g}

/-- Selecting a child preserves every common prefix of the original request. -/
theorem RequestUnderPrefix.childReq (i : Fin m) (π : Space i.val) (a : ℝ)
    {R : PacketRequest m n k b} (input : RequestUnderPrefix j μ R) :
    RequestUnderPrefix j μ (childReq i π a R) := by
  classical
  exact ⟨fun l mem => input.labels l (Finset.mem_filter.mp mem).1,
    fun u mem => input.uses u (List.mem_filter.mp mem).1,
    fun t mem => input.transitions t (List.mem_filter.mp mem).1⟩

/-- Child tails below a common parent prefix supply the same two signed entries
for every request at the parent band. -/
def BandParentEntries.of_childPreservation {BA : BandAtlas BD} (RE : BandRootEstimates BA)
    (children : ∀ a, (BD.tail a).PreservesRequestPrefix i π) : BandParentEntries RE :=
  BandParentEntries.of_underPrefix RE (fun a R =>
    children a _ (childReq_isPrefix i hi π a R) (childReq_underPrefix i π a R))

/-- The selected band keeps a common prefix when its root and coefficient
preparations keep that prefix on their actual requests. -/
theorem bandDemand_underPrefix (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (root : UnderPrefix j μ (⟨i.castSucc, π⟩ : PacketLabel m))
    (children : ∀ a, (BD.tail a).PreservesRequestPrefix j μ)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (input : RequestUnderPrefix j μ R)
    (rootDemand : RequestUnderPrefix j μ (RE.demand R hR)) :
    RequestUnderPrefix j μ (bandDemand BA RE R hR) := by
  have base := tailRequested_underPrefix input root
  have parts (P : PacketRequest m n k b) (mem : P ∈ demandParts BA RE R hR) :
      RequestUnderPrefix j μ P := by
    simp only [demandParts, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | ⟨a, _, rfl⟩
    · exact rootDemand
    · exact children a _ (childReq_isPrefix i hi π a R) (RequestUnderPrefix.childReq i π a input)
  refine ⟨?_, ?_, ?_⟩
  · intro l asked
    rcases (joinReqs_mem_labels _ _ _).mp asked with original | ⟨P, selected, mem⟩
    · exact base.labels l original
    · exact (parts P selected).labels l mem
  · intro u asked
    rcases (joinReqs_mem_uses _ _ _).mp asked with original | ⟨P, selected, mem⟩
    · exact base.uses u original
    · exact (parts P selected).uses u mem
  · intro t asked
    rcases (joinReqs_mem_transitions _ _ _).mp asked with original | ⟨P, selected, mem⟩
    · exact base.transitions t original
    · exact (parts P selected).transitions t mem

#print axioms RequestUnderPrefix.childReq
#print axioms BandParentEntries.of_childPreservation
#print axioms bandDemand_underPrefix

end Hilbert16.OwningSymbols
