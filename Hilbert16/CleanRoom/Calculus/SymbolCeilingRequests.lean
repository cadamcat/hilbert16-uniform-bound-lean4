import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.DerivativeItems
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsRead
import Hilbert16.CleanRoom.Tools.JointLawMemberDemands
/-! # The demand of a symbol at a fixed request with the controls of a member

A request fixed before the ceiling, with the side weight, the angles and the backstep of a member put in, agrees with it before the
ceiling. A symbol which agrees before the ceiling then demands there what it demands at the fixed request, with the side weight,
the angles and the backstep of the member. So its demand refines the member as soon as the member contains the demand at the fixed
request, its retained joins, its orders and its room: conditions on data fixed before the answer.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,95–127,356–402,417–429`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- `R` with the side weight, the angles and the backstep of `W`. -/
def withCeilingOf (R W : PacketRequest m n k b) : PacketRequest m n k b :=
  { R with
    minimumSideWeight := W.minimumSideWeight
    minimumSideWeight_positive := W.minimumSideWeight_positive
    maximumJoinEpsilon := W.maximumJoinEpsilon
    maximumJoinEpsilon_positive := W.maximumJoinEpsilon_positive
    backstep := W.backstep
    backstep_positive := W.backstep_positive }

theorem sameBeforeCeiling_withCeilingOf (R W : PacketRequest m n k b) : R.SameBeforeCeiling (withCeilingOf R W) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailRequest_withCeilingOf {i : Fin m} {R : PacketRequest m n k b} (W : PacketRequest m n k b) (h : TailRequest i R) :
    TailRequest i (withCeilingOf R W) :=
  h

/-- The demand of a symbol which agrees before the ceiling, at a fixed request with the side weight, the angles and the backstep of
a member, refines the member when the member contains the demand at the fixed request, its retained joins, its orders and its room.
Source: `03-separation.tex:91–112,191–204`; `04-calculus.tex:34–77,95–127,356–402`. -/
theorem symbol_refines_withCeilingOf {C : PacketCore Tag F n b} {i : Fin m} {slot : ComplexDerivativeSlot (n + k)}
    (s : OwningDerivativeSymbol C i slot) (hs : SymbolCeilingRead s) {R₀ W : PacketRequest m n k b} (hR₀ : TailRequest i R₀)
    (inW : DemandsIn (s.demand R₀ hR₀) W) (joins : R₀.retainedJoins ⊆ W.retainedJoins)
    (jet : (s.demand R₀ hR₀).jetOrder ≤ W.jetOrder) (taylor : (s.demand R₀ hR₀).taylorOrder ≤ W.taylorOrder)
    (smaller : W.ordinary.smaller ⊆ (s.demand R₀ hR₀).ordinary.smaller)
    (larger : W.ordinary.larger ⊆ (s.demand R₀ hR₀).ordinary.larger) :
    (s.demand (withCeilingOf R₀ W) (tailRequest_withCeilingOf W hR₀)).Refines W := by
  have same := hs R₀ (withCeilingOf R₀ W) hR₀ (tailRequest_withCeilingOf W hR₀) (sameBeforeCeiling_withCeilingOf R₀ W)
  have loose := s.demand_loose (withCeilingOf R₀ W) (tailRequest_withCeilingOf W hR₀)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [same.labels]; exact inW.labels
  · rw [loose.retainedJoins]; exact joins
  · rw [same.derivatives]; exact inW.words
  · intro u hu; rw [same.domainUses] at hu; exact inW.uses u hu
  · exact loose.minimumSideWeight.le
  · exact fun j => (congrFun loose.maximumJoinEpsilon j).ge
  · intro t ht; rw [same.transitions] at ht; exact inW.transitions t ht
  · rw [same.normalizations]; exact inW.normalizations
  · rw [same.jetOrder]; exact jet
  · rw [same.taylorOrder]; exact taylor
  · exact loose.backstep.le
  · rw [same.ordinary]; exact smaller
  · rw [same.ordinary]; exact larger
  · intro U hU; rw [same.ordinaryDomainRequirements] at hU; exact inW.named U hU

#print axioms symbol_refines_withCeilingOf

end Hilbert16.CleanRoom.JointGrowth
