import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.BackgroundRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.FactorRequestUnderPrefix
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
/-! # The common prefixes of sum and product demands

Source: 04-calculus.tex:245–268,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {i p : Fin m}
  {μ : Space i.val} {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

/-- Preparation by a selected tail preserves the common prefix of its items. -/
def PacketTailCore.PreservesRequestPrefix (T : PacketTailCore C D p π g)
    (i : Fin m) (μ : Space i.val) : Prop :=
  ∀ R (hR : PrefixTailRequest p π R), RequestUnderPrefix i μ R →
    RequestUnderPrefix i μ (T.demand R hR)

private theorem requestUnderPrefix_unionReq {L R : PacketRequest m n k b}
    (left : RequestUnderPrefix i μ L) (right : RequestUnderPrefix i μ R) :
    RequestUnderPrefix i μ (unionReq L R) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l asked
    exact (Finset.mem_union.mp asked).elim (left.labels l) (right.labels l)
  · intro u used
    exact (List.mem_append.mp used).elim (left.uses u) (right.uses u)
  · intro t asked
    exact (List.mem_append.mp asked).elim (left.transitions t) (right.transitions t)

theorem sumLeafDemand_underPrefix (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    (first : T₁.PreservesRequestPrefix i μ) (second : T₂.PreservesRequestPrefix i μ)
    (root : UnderPrefix i μ (⟨p.castSucc, π⟩ : PacketLabel m))
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p π R)
    (input : RequestUnderPrefix i μ R) :
    RequestUnderPrefix i μ (sumLeafDemand T₁ T₂ R hR) := by
  have mapped := summandRequest_underPrefix T₁.atlas T₂.atlas input
  have left : RequestUnderPrefix i μ (firstSummandDemand T₁ T₂ R hR) := first _ _ mapped
  have right : RequestUnderPrefix i μ (secondSummandDemand T₁ T₂ R hR) := second _ _ mapped
  have all := requestUnderPrefix_unionReq
    (requestUnderPrefix_unionReq (tailRequested_underPrefix input root) left) right
  exact ⟨all.labels, all.uses, all.transitions⟩

theorem productLeafDemand_underPrefix (T₁ : PacketTailCore C D p π g)
    (T₂ : PacketTailCore C D p π' h) (hN₁ : NormalAtlas p π T₁.atlas)
    (hN₂ : NormalAtlas p π' T₂.atlas) (first : T₁.PreservesRequestPrefix i μ)
    (second : T₂.PreservesRequestPrefix i μ) (parent : i ≤ p)
    (leftPrefix : ∀ x : Fin i.val, π (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = μ x)
    (rightPrefix : ∀ x : Fin i.val, π' (Fin.castLE (Fin.le_iff_val_le_val.mp parent) x) = μ x)
    (root : UnderPrefix i μ (⟨p.castSucc, π + π'⟩ : PacketLabel m))
    {R : PacketRequest m n k b} (hR : PrefixTailRequest p (π + π') R)
    (input : RequestUnderPrefix i μ R) :
    RequestUnderPrefix i μ (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) := by
  have left := factorRequest_underPrefix hN₁ hN₂ true parent leftPrefix rightPrefix input
  have right := factorRequest_underPrefix hN₁ hN₂ false parent leftPrefix rightPrefix input
  have firstDemand : RequestUnderPrefix i μ (leftDemand T₁ T₂ hN₁ hN₂ R hR) := first _ _ left
  have secondDemand : RequestUnderPrefix i μ (rightDemand T₁ T₂ hN₁ hN₂ R hR) := second _ _ right
  have all := requestUnderPrefix_unionReq
    (requestUnderPrefix_unionReq (tailRequested_underPrefix input root) firstDemand) secondDemand
  exact ⟨all.labels, all.uses, all.transitions⟩

#print axioms sumLeafDemand_underPrefix
#print axioms productLeafDemand_underPrefix

end Hilbert16.OwningSymbols
