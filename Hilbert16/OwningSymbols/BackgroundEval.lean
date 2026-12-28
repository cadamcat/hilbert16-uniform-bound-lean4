import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.BackgroundAtlas
import Hilbert16.OwningSymbols.Pending.BackgroundEvaluation
import Hilbert16.OwningSymbols.PrefixLabels
/-!
# The chosen evaluation of a background tail

Source: 04-calculus.tex:93–109,141–158.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The chosen evaluation of the restricted background atlas on the demand. -/
def backgroundEval (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W : PacketRequest m n k b)
    (hW : (backgroundDemand l p π R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) : TailEvalOn (backgroundDemand l p π R) (restrictedAtlas C l p π) E :=
  (backgroundEvaluation_exists C l p π R hR W hW T E).choose

theorem backgroundEval_spec (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W : PacketRequest m n k b)
    (hW : (backgroundDemand l p π R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) :
    (∀ sign α, UnderPrefix p π α →
      (backgroundEval C l p π R hR W hW T E).domain sign α = E.backgroundRawDomain l sign α ∧
        ∀ word, ((backgroundEval C l p π R hR W hW T E).raw sign α).jet word =
          (E.backgroundRaw l sign α).jet word) ∧
    ∀ sign α, ¬ UnderPrefix p π α → ∀ word z,
      ((backgroundEval C l p π R hR W hW T E).raw sign α).jet word z = 0 :=
  ⟨(backgroundEvaluation_exists C l p π R hR W hW T E).choose_spec.1,
    (backgroundEvaluation_exists C l p π R hR W hW T E).choose_spec.2.1⟩

/-- Under the prefix the chosen evaluation keeps the lift of the packet's background raw
evaluation, at every label including the leaves. -/
theorem backgroundEval_lift (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W : PacketRequest m n k b)
    (hW : (backgroundDemand l p π R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) :
    ∀ sign α, UnderPrefix p π α →
      ((backgroundEval C l p π R hR W hW T E).raw sign α).lift = (E.backgroundRaw l sign α).lift :=
  (backgroundEvaluation_exists C l p π R hR W hW T E).choose_spec.2.2.1

/-- Outside the prefix the chosen evaluation has the whole plane as its domain. -/
theorem backgroundEval_domain_outside (C : PacketCore Tag F n b) (l p : Fin m) (π : Space p.val)
    (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (W : PacketRequest m n k b)
    (hW : (backgroundDemand l p π R).Refines W) (T : PacketTest F n b W)
    (E : PacketEvaluation C T) :
    ∀ sign α, ¬ UnderPrefix p π α → (backgroundEval C l p π R hR W hW T E).domain sign α = Set.univ :=
  (backgroundEvaluation_exists C l p π R hR W hW T E).choose_spec.2.2.2

end Hilbert16.OwningSymbols
