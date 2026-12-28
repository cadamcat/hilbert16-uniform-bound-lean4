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
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.NormalTails
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandHeld
import Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes
import Hilbert16.OwningSymbols.ProductAtlasDef
import Hilbert16.OwningSymbols.ProductDefs
import Hilbert16.OwningSymbols.SumAtlasDef
import Hilbert16.OwningSymbols.SumDefs
import Hilbert16.OwningSymbols.Tails
/-! # Held entering prefixes under arithmetic preparation

Source: 03-separation.tex:132–147 and 04-calculus.tex:245–268,280–304.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open private tailRequested_keepsOwnedEntryPrefixesAt
  from Hilbert16.OwningSymbols.Pending.BandOwnedEntryPrefixes

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem unionReq_keepsOwnedEntryPrefixesAt {j : Fin m} {L₁ L₂ R₁ R₂ : PacketRequest m n k b}
    (oldLeft : OwnedEntryPrefixesAt j L₁ R₁) (oldRight : OwnedEntryPrefixesAt j L₂ R₂) :
    OwnedEntryPrefixesAt j (unionReq L₁ L₂) (unionReq R₁ R₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro l asked fresh depth
    rcases Finset.mem_union.mp asked with inLeft | inRight
    · exact Finset.mem_union_left _ (oldLeft.1 l inLeft
        (fun old => fresh (Finset.mem_union_left _ old)) depth)
    · exact Finset.mem_union_right _ (oldRight.1 l inRight
        (fun old => fresh (Finset.mem_union_right _ old)) depth)
  · intro u asked fresh owned owner
    rcases List.mem_append.mp asked with inLeft | inRight
    · exact (oldLeft.2.1 u inLeft (fun old => fresh (List.mem_append_left _ old)) owned owner).imp id
        (Finset.mem_union_left _)
    · exact (oldRight.2.1 u inRight (fun old => fresh (List.mem_append_right _ old)) owned owner).imp id
        (Finset.mem_union_right _)
  · intro t asked fresh depth
    rcases List.mem_append.mp asked with inLeft | inRight
    · exact Finset.mem_union_left _ (oldLeft.2.2 t inLeft
        (fun old => fresh (List.mem_append_left _ old)) depth)
    · exact Finset.mem_union_right _ (oldRight.2.2 t inRight
        (fun old => fresh (List.mem_append_right _ old)) depth)

theorem unionReq_keepsOwnedEntryPrefixes {L₁ L₂ R₁ R₂ : PacketRequest m n k b}
    (same : L₁.retainedJoins = L₂.retainedJoins)
    (left : HeldOwnedEntryPrefixes L₁ R₁) (right : HeldOwnedEntryPrefixes L₂ R₂) :
    HeldOwnedEntryPrefixes (unionReq L₁ L₂) (unionReq R₁ R₂) := by
  intro j joined
  have join : j ∈ L₁.retainedJoins :=
    (Finset.mem_union.mp joined).elim id (fun atRight => same.symm ▸ atRight)
  exact unionReq_keepsOwnedEntryPrefixesAt (left j join) (right j (same ▸ join))

variable {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {π π' : Space p.val} {g h : Bool → LiftedFunction Tag (n + k)}

theorem sumLeafDemand_keepsOwnedEntryPrefixes
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π h)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest p π L)
    (hR : PrefixTailRequest p π R) (input : HeldOwnedEntryPrefixes L R)
    (first : HeldOwnedEntryPrefixes (firstSummandDemand T₁ T₂ L hL) (firstSummandDemand T₁ T₂ R hR))
    (second : HeldOwnedEntryPrefixes (secondSummandDemand T₁ T₂ L hL) (secondSummandDemand T₁ T₂ R hR)) :
    HeldOwnedEntryPrefixes (sumLeafDemand T₁ T₂ L hL) (sumLeafDemand T₁ T₂ R hR) := by
  have j₁ : (firstSummandDemand T₁ T₂ L hL).retainedJoins = L.retainedJoins :=
    (T₁.demand_loose _ _).retainedJoins
  have j₂ : (secondSummandDemand T₁ T₂ L hL).retainedJoins = L.retainedJoins :=
    (T₂.demand_loose _ _).retainedJoins
  have together :
      (unionReq (tailRequested p π L) (firstSummandDemand T₁ T₂ L hL)).retainedJoins =
        (secondSummandDemand T₁ T₂ L hL).retainedJoins := by
    change L.retainedJoins ∪ (firstSummandDemand T₁ T₂ L hL).retainedJoins = _
    rw [j₁, j₂, Finset.union_self]
  have base : HeldOwnedEntryPrefixes (tailRequested p π L) (tailRequested p π R) :=
    fun j join => tailRequested_keepsOwnedEntryPrefixesAt p π (input j join)
  exact unionReq_keepsOwnedEntryPrefixes together
    (unionReq_keepsOwnedEntryPrefixes j₁.symm base first) second

theorem productLeafDemand_keepsOwnedEntryPrefixes
    (T₁ : PacketTailCore C D p π g) (T₂ : PacketTailCore C D p π' h)
    (hN₁ : NormalAtlas p π T₁.atlas) (hN₂ : NormalAtlas p π' T₂.atlas)
    {L R : PacketRequest m n k b} (hL : PrefixTailRequest p (π + π') L)
    (hR : PrefixTailRequest p (π + π') R) (input : HeldOwnedEntryPrefixes L R)
    (left : HeldOwnedEntryPrefixes (leftDemand T₁ T₂ hN₁ hN₂ L hL) (leftDemand T₁ T₂ hN₁ hN₂ R hR))
    (right : HeldOwnedEntryPrefixes (rightDemand T₁ T₂ hN₁ hN₂ L hL) (rightDemand T₁ T₂ hN₁ hN₂ R hR)) :
    HeldOwnedEntryPrefixes (productLeafDemand T₁ T₂ hN₁ hN₂ L hL)
      (productLeafDemand T₁ T₂ hN₁ hN₂ R hR) := by
  have j₁ : (leftDemand T₁ T₂ hN₁ hN₂ L hL).retainedJoins = L.retainedJoins :=
    (T₁.demand_loose _ _).retainedJoins
  have j₂ : (rightDemand T₁ T₂ hN₁ hN₂ L hL).retainedJoins = L.retainedJoins :=
    (T₂.demand_loose _ _).retainedJoins
  have together :
      (unionReq (tailRequested p (π + π') L) (leftDemand T₁ T₂ hN₁ hN₂ L hL)).retainedJoins =
        (rightDemand T₁ T₂ hN₁ hN₂ L hL).retainedJoins := by
    change L.retainedJoins ∪ (leftDemand T₁ T₂ hN₁ hN₂ L hL).retainedJoins = _
    rw [j₁, j₂, Finset.union_self]
  have base : HeldOwnedEntryPrefixes (tailRequested p (π + π') L) (tailRequested p (π + π') R) :=
    fun j join => tailRequested_keepsOwnedEntryPrefixesAt p (π + π') (input j join)
  exact unionReq_keepsOwnedEntryPrefixes together
    (unionReq_keepsOwnedEntryPrefixes j₁.symm base left) right

#print axioms sumLeafDemand_keepsOwnedEntryPrefixes
#print axioms productLeafDemand_keepsOwnedEntryPrefixes

end Hilbert16.OwningSymbols
