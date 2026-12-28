import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Pending.SharedTailBounds
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# Symbol tails as owning derivative symbols

Source: 04-calculus.tex:93–127,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A symbol tail is an owning derivative symbol: its zero-prefix tail requests
are the tail requests of the owning band.
Source: 04-calculus.tex:93–127,356–390. -/
def SymbolTail.toSymbol {C : PacketCore Tag F n b} {D : PacketData C} {i : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (T : SymbolTail C D i slot) :
    OwningDerivativeSymbol C i slot where
  atlas := T.atlas
  actual := fun sign => by
    rw [T.root_eq sign]
    exact owningDerivative_local_formula C sign i slot
  support := fun sign ν hν =>
    ⟨fun j hj => T.prefix_support sign ν hν j hj, T.nonneg sign ν hν⟩
  zero_reachable := T.zero_reachable
  formula := T.formula
  demand := fun R hR => T.demand R (TailRequest.toPrefix hR)
  demand_refines := fun R hR => T.demand_refines R (TailRequest.toPrefix hR)
  demand_guarded := fun R hR => T.demand_guarded R (TailRequest.toPrefix hR)
  demand_loose := fun R hR => T.demand_loose R (TailRequest.toPrefix hR)
  demand_raiseSideWeight := fun R hR W => T.demand_raiseSideWeight R (TailRequest.toPrefix hR) W
  demand_transitions := fun L R hL hR =>
    T.demand_transitions L R (TailRequest.toPrefix hL) (TailRequest.toPrefix hR)
  demand_growthExtension := fun L R hL hR h =>
    T.demand_growthExtension L R (TailRequest.toPrefix hL) (TailRequest.toPrefix hR) h
  demand_mono := fun L R hL hR h =>
    T.demand_mono L R (TailRequest.toPrefix hL) (TailRequest.toPrefix hR) h
  demand_itemFits := T.demand_itemFits.elim fun X hX =>
    ⟨X, fun L R hL hR h => hX L R (TailRequest.toPrefix hL) (TailRequest.toPrefix hR) h⟩
  demand_floor := T.demand_floor.elim fun Lst h =>
    ⟨Lst, h.1, h.2.1, fun E hE hfree => h.2.2 E (TailRequest.toPrefix hE) hfree⟩
  evaluate := fun R hR W hW Tst E => T.evaluate R (TailRequest.toPrefix hR) W hW Tst E
  evaluate_weaken := fun R hR => T.evaluate_weaken R (TailRequest.toPrefix hR)
  demand_sameShape := fun L L' _ _ h => T.demand_sameShape L L' _ _ h
  growth_sameShape := T.growth_sameShape
  growth := T.growth
  growth_raiseSideWeight := T.growth_raiseSideWeight
  growthOfBase := fun R hR W hW ι A E L hL K hLR hK =>
    T.growthOfBase R (TailRequest.toPrefix hR) W hW ι A E L (TailRequest.toPrefix hL) K hLR hK
  sideNeed := T.sideNeed
  sideNeed_raiseSideWeight := T.sideNeed_raiseSideWeight
  bounds := fun R hR hG W hW ι A E B K hK hS =>
    (T.bounds R (TailRequest.toPrefix hR) hG W hW ι A E B K hK hS).some.toShared

end Hilbert16.OwningSymbols
