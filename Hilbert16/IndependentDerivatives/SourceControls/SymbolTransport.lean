import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.IndependentDerivatives.SourceControls.Pending.SharedTailFactors
import Hilbert16.OwningSymbols.SymbolConversion
/-! # Owning symbols retain the source supplier of their actual tail

Source: 03-separation.tex:174–204; 04-calculus.tex:95–127,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A source factor is fixed by the full request before the family. One
shared bound witness retains the original sources and both relative factors.
The old owning-symbol fields, including its full evaluation, are retained. -/
def OwningSymbolFactorTransport {C : PacketCore Tag F n b} {q : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (S : OwningDerivativeSymbol C q slot)
    (theta : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : TailRequest q R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (S.demand R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (S.demand R hR) K → S.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : Blueprint.TailBoundsOn (requestedTailRequest q R) S.atlas A E B
          (fun i => S.evaluate R hR W hW (A.test i) (E i)),
        SharedTailSourceFactorOutput B TB (theta R)

/-- Select one stronger split-tail witness and convert that same object to
shared bounds for the actual symbol. The joined threshold keeps its source
factors, losses, reserve and full transitions.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–127,356–402,407–452. -/
theorem symbolTail_factorTransport {C : PacketCore Tag F n b} {D : PacketData C}
    {q : Fin m} {slot : ComplexDerivativeSlot (n + k)} (T : SymbolTail C D q slot)
    (theta : PacketRequest m n k b → ℝ) (hT : TailFactorTransport T.toPacketTailCore theta) :
    OwningSymbolFactorTransport T.toSymbol theta := by
  intro R hR hG W hW ι A E B K hK hside
  obtain ⟨TB, hTB⟩ := hT R (TailRequest.toPrefix hR) hG W hW ι A E B K hK hside
  exact ⟨sharedTailBoundsOf TB, (sharedTailBoundsOf_factor_output TB hTB).1⟩

end Hilbert16.IndependentDerivatives
