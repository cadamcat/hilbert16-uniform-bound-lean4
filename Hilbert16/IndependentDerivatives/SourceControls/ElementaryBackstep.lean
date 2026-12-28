import Batteries.Tactic.OpenPrivate
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackgroundTail
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.FreeTail
import Hilbert16.IndependentDerivatives.SourceControls.PrefixTail
import Hilbert16.IndependentDerivatives.SourceControls.ZeroTail
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.BackgroundEval
import Hilbert16.OwningSymbols.FreeAtlas
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.BackgroundDemandMono
import Hilbert16.OwningSymbols.Pending.BackgroundEvaluation
import Hilbert16.OwningSymbols.Pending.TailBoundsRestrict
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-! # Fixed domains of the elementary tails

Source: 03-separation.tex:91–112,1380–1392 and 04-calculus.tex:46–77,95–109,315–354,356–402.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open private freeTailEval freeTailEval_spec freeTailEval_covers from Hilbert16.IndependentDerivatives.SourceControls.FreeTail

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The zero function uses its fixed global formula. Source: 04-calculus.tex:95–109,245–268. -/
theorem zeroTail_backstep (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) :
    TailBackstepStable (zeroTailCoreOf C D p π) where
  demand _ _ _ _ _ := rfl
  domain _ _ _ _ _ _ _ _ _ _ := rfl
  side _ _ _ _ := rfl
  covers _ _ _ _ _ _ z _ _ _ _ := Set.mem_univ z

/-- A constant uses its fixed global formula. Source: 04-calculus.tex:95–109,245–268. -/
theorem constTail_backstep (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) :
    TailBackstepStable (constTailCoreOf C D p π c) where
  demand _ _ _ _ _ := rfl
  domain _ _ _ _ _ _ _ _ _ _ := rfl
  side _ _ _ _ := rfl
  covers _ _ _ _ _ _ z _ _ _ _ := Set.mem_univ z

/-- Adjoining the fixed prefix keeps the original evaluations at all labels.
Source: 04-calculus.tex:95–109,245–268. -/
theorem prefixTail_backstep {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)} (T : PacketTailCore C D p π g)
    (ht : TailBackstepStable T) : TailBackstepStable (prefixTailCoreOf T) := ht

/-- The selected free-node evaluation uses its fixed root room and the
global constant domains at all remaining labels. Source: 04-calculus.tex:46–77,356–363. -/
theorem freeSymbol_backstep (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (slot : ComplexDerivativeSlot (n + k)) (l : Fin k) (hl : F.freeNode l = i)
    (V : FreeSymbolAtlas C i slot (freeSymbolValue slot l)) :
    TailBackstepStable (freeSymbolTailOfAtlas C D i slot l hl V).toPacketTailCore := by
  classical
  refine ⟨fun _ _ _ _ _ => rfl, ?_, fun _ _ _ _ => rfl,
    fun R _ W hw U E z _ sign α =>
      freeTailEval_covers slot l V R W U E hw.2.2.2.2.2.2.2.2.2.2.1 sign α z⟩
  intro R hR c hc hX W hW hW' U E
  let X := R.withBackstep c hc
  have bx : X.backstep ≤ W.backstep := hW'.2.2.2.2.2.2.2.2.2.2.1
  have br : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  change (freeTailEval slot l V X W U E bx).domain = (freeTailEval slot l V R W U E br).domain
  have hx := freeTailEval_spec slot l V X W U E bx
  have hr := freeTailEval_spec slot l V R W U E br
  funext sign α
  by_cases root : α = ⟨i.castSucc, 0⟩
  · subst α
    exact (hx.1 sign).trans (hr.1 sign).symm
  · exact (hx.2.2 sign α root).1.trans (hr.2.2 sign α root).1.symm

/-- The background demand retains the same ordinary cut when only the backstep changes.
Its evaluation on the prefix reads the given packet's background raw domains.
Source: 04-calculus.tex:46–77,95–109,141–158,315–354. -/
theorem backgroundTail_backstep (C : PacketCore Tag F n b) (D : PacketData C)
    (l p : Fin m) (π : Space p.val) :
    TailBackstepStable (backgroundTailCoreOf C D l p π) := by
  classical
  refine ⟨fun _ _ _ _ _ => rfl, ?_, fun _ _ _ _ => rfl, ?_⟩
  swap
  · intro R hR W hw U E z cover sign α used
    have le : (backgroundDemand l p π R).Refines W :=
      (backgroundRoomDemand_refines (C.backgroundAtlas l) l p π _).trans hw
    change z ∈ (backgroundEval C l p π R hR W le U E).domain sign α
    by_cases key : UnderPrefix p π α
    · rw [((backgroundEval_spec C l p π R hR W le U E).1 sign α key).1]
      have hd : U.MainDemandAt (backgroundDemand l p π R) sign α z :=
        tail_demand_inclusion (S := backgroundDemand l p π R) (S' := tailRequested p π R)
          (fun _ hx => hx)
          (fun u hu => (mem_backgroundDemand_uses l p π R u).mpr (Or.inl hu)) used
      obtain ⟨v, hv, rfl, hb, rfl, ho, hz⟩ := backgroundDemand_occurrence l p π hd
      exact cover.2 v (le.2.2.2.1 _ hv) l hb ho hz
    · rw [backgroundEval_domain_outside C l p π R hR W le U E sign α key]
      exact Set.mem_univ _
  intro R hR c hc hX W hW hW' U E
  let X := R.withBackstep c hc
  have bx : (backgroundDemand l p π X).Refines W :=
    (backgroundRoomDemand_refines (C.backgroundAtlas l) l p π _).trans hW'
  have br : (backgroundDemand l p π R).Refines W :=
    (backgroundRoomDemand_refines (C.backgroundAtlas l) l p π _).trans hW
  change (backgroundEval C l p π X hX W bx U E).domain =
    (backgroundEval C l p π R hR W br U E).domain
  funext sign α
  by_cases key : UnderPrefix p π α
  · exact ((backgroundEval_spec C l p π X hX W bx U E).1 sign α key).1.trans
      ((backgroundEval_spec C l p π R hR W br U E).1 sign α key).1.symm
  · exact (backgroundEval_domain_outside C l p π X hX W bx U E sign α key).trans
      (backgroundEval_domain_outside C l p π R hR W br U E sign α key).symm

end Hilbert16.IndependentDerivatives
