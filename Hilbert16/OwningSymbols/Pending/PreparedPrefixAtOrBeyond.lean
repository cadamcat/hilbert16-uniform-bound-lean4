import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.BandDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.BandParentEntries
import Hilbert16.OwningSymbols.Pending.BandTailCore
import Hilbert16.OwningSymbols.Pending.ChildRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
/-! # Common prefixes of prepared items at or beyond the parent band

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private childDemand demandParts childReq_isPrefix joinReqs_mem_labels joinReqs_mem_uses joinReqs_mem_transitions
  from Hilbert16.OwningSymbols.Pending.BandTailCore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p i j : Fin m}
  {hi : i.val + 1 < m} {π : Space i.val} {ρ : Space p.val} {μ : Space j.val}
  {g : Bool → LiftedFunction Tag (n + k)} {BD : BandData C D i hi π g}

/-- Each item reaching the specified prefix depth agrees with that prefix.
Earlier fixed reads may belong to the same preparation. -/
structure RequestUnderPrefixAtOrBeyond (j : Fin m) (μ : Space j.val) (R : PacketRequest m n k b) : Prop where
  labels : ∀ l ∈ R.labels, j.val ≤ l.2.1.val → UnderPrefix j μ l.2
  uses : ∀ u ∈ R.domainUses, j.val ≤ u.label.1.val → UnderPrefix j μ u.label
  transitions : ∀ t ∈ R.transitions, j.val ≤ t.band.val → UnderPrefix j μ ⟨t.band.castSucc, t.prefixValues⟩

theorem RequestUnderPrefix.atOrBeyond {R : PacketRequest m n k b} (input : RequestUnderPrefix j μ R) :
    RequestUnderPrefixAtOrBeyond j μ R :=
  ⟨fun l mem _ => input.labels l mem, fun u mem _ => input.uses u mem,
    fun t mem _ => input.transitions t mem⟩

def PacketTailCore.PreservesRequestPrefixAtOrBeyond (T : PacketTailCore C D p ρ g)
    (j : Fin m) (μ : Space j.val) : Prop :=
  ∀ R (hR : PrefixTailRequest p ρ R), RequestUnderPrefix j μ R →
    RequestUnderPrefixAtOrBeyond j μ (T.demand R hR)

theorem PacketTailCore.PreservesRequestPrefix.atOrBeyond {T : PacketTailCore C D p ρ g}
    (input : T.PreservesRequestPrefix j μ) : T.PreservesRequestPrefixAtOrBeyond j μ :=
  fun R hR under => (input R hR under).atOrBeyond

/-- Selecting a child requires its entries at the parent band and later.
Earlier fixed reads use the earlier ambient preparation. -/
def BandParentEntries.of_childPreservationAtOrBeyond {BA : BandAtlas BD} (RE : BandRootEstimates BA)
    (children : ∀ a, (BD.tail a).PreservesRequestPrefixAtOrBeyond i π) : BandParentEntries RE := by
  have within (a : ℝ) (R : PacketRequest m n k b) :
      RequestUnderPrefixAtOrBeyond i π (childDemand BD a R) :=
    children a _ (childReq_isPrefix i hi π a R) (childReq_underPrefix i π a R)
  exact BandParentEntries.of_childrenUnderPrefixAtOrBeyond RE
    (fun a R l mem _ depth => (within a R).labels l mem depth.le)
    (fun a R u mem _ depth => (within a R).uses u mem depth)
    (fun a R t mem depth => (within a R).transitions t mem depth.le)

theorem RequestUnderPrefixAtOrBeyond.unionReq {L R : PacketRequest m n k b}
    (left : RequestUnderPrefixAtOrBeyond j μ L) (right : RequestUnderPrefixAtOrBeyond j μ R) :
    RequestUnderPrefixAtOrBeyond j μ (unionReq L R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l asked depth
    exact (Finset.mem_union.mp asked).elim (fun old => left.labels l old depth) (fun new => right.labels l new depth)
  · intro u used depth
    exact (List.mem_append.mp used).elim (fun old => left.uses u old depth) (fun new => right.uses u new depth)
  · intro t asked depth
    exact (List.mem_append.mp asked).elim (fun old => left.transitions t old depth) (fun new => right.transitions t new depth)

theorem bandDemand_underPrefixAtOrBeyond (BA : BandAtlas BD) (RE : BandRootEstimates BA)
    (root : UnderPrefix j μ (⟨i.castSucc, π⟩ : PacketLabel m))
    (children : ∀ a, (BD.tail a).PreservesRequestPrefixAtOrBeyond j μ)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest i π R)
    (input : RequestUnderPrefix j μ R)
    (rootDemand : RequestUnderPrefixAtOrBeyond j μ (RE.demand R hR)) :
    RequestUnderPrefixAtOrBeyond j μ (bandDemand BA RE R hR) := by
  have base := tailRequested_underPrefix input root
  have parts (P : PacketRequest m n k b) (mem : P ∈ demandParts BA RE R hR) :
      RequestUnderPrefixAtOrBeyond j μ P := by
    simp only [demandParts, List.mem_cons, List.mem_map] at mem
    rcases mem with rfl | ⟨a, _, rfl⟩
    · exact rootDemand
    · exact children a _ (childReq_isPrefix i hi π a R) (RequestUnderPrefix.childReq i π a input)
  refine ⟨?_, ?_, ?_⟩
  · intro l asked depth
    rcases (joinReqs_mem_labels _ _ _).mp asked with original | ⟨P, selected, mem⟩
    · exact base.labels l original
    · exact (parts P selected).labels l mem depth
  · intro u asked depth
    rcases (joinReqs_mem_uses _ _ _).mp asked with original | ⟨P, selected, mem⟩
    · exact base.uses u original
    · exact (parts P selected).uses u mem depth
  · intro t asked depth
    rcases (joinReqs_mem_transitions _ _ _).mp asked with original | ⟨P, selected, mem⟩
    · exact base.transitions t original
    · exact (parts P selected).transitions t mem depth

#print axioms BandParentEntries.of_childPreservationAtOrBeyond
#print axioms bandDemand_underPrefixAtOrBeyond

end Hilbert16.OwningSymbols
