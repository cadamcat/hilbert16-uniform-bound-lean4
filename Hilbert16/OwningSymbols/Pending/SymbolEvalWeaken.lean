import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeCoefficients
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.Band
import Hilbert16.OwningSymbols.Pending.SymbolEvaluation
import Hilbert16.OwningSymbols.SymbolBand
import Hilbert16.OwningSymbols.SymbolDemand
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.OwningDerivativeFunctions
/-!
# Band evaluations of an owning symbol do not see forgotten demands

Source: 04-calculus.tex:93–109,101–158,356–390.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- At the same backstep the root band keeps its room. All other
domains of the grafted symbol depend only on the band index.
Source: 03-separation.tex:91–112; 04-calculus.tex:93–109,101–158. -/
theorem symbolEvaluation_weaken (C : PacketCore Tag F n b) (D : PacketData C) (i : Fin m)
    (hi : i.val + 1 < m) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, nextBand i hi ≤ q → ∀ slot' : ComplexDerivativeSlot (n + k),
      SymbolTail C D q slot')
    (hsource : LaterSlotSources C D i hi slot σ)
    (BA : BandAtlas (symbolBandData C D i hi slot σ hsource)) (R : PacketRequest m n k b)
    (hR : PrefixTailRequest i 0 R) (W W' : PacketRequest m n k b)
    (hW : (symbolDemand C i hi R).Refines W) (hW' : (symbolDemand C i hi R).Refines W')
    (h : W.Refines W') (hB : W.backstep = W'.backstep) (T : PacketTest F n b W') (E : PacketEvaluation C T) :
    (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W hW (T.weaken h) (E.weaken h)).choose.domain =
      (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W' hW' T E).choose.domain := by
  have hs :=
    (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W hW (T.weaken h) (E.weaken h)).choose_spec
  have hs' :=
    (symbolEvaluation_exists C D i hi slot σ hsource BA R hR W' hW' T E).choose_spec
  funext sign α
  by_cases hroot : α = ⟨i.castSucc, (0 : Space i.val)⟩
  · subst α
    rw [hs.1 sign, hs'.1 sign, T.weaken_room_of_backstep h hB]
  · by_cases hband : α.1.val = i.val
    · rw [hs.2.2.2.1 sign α hroot hband,
        hs'.2.2.2.1 sign α hroot hband]
    · rw [hs.2.2.2.2 sign α hroot hband,
        hs'.2.2.2.2 sign α hroot hband]

end Hilbert16.OwningSymbols
