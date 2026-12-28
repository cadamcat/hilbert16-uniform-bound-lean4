import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.SourceTuples
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
/-!
# Coherence of the derivative core

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,223–241.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Coherence of the derivative's raws: the derivative core takes every lift as its own
primitive lift (`K.primitiveLift_injective`), so equal primitive lifts are equal lifts and
the overlap of the representatives identifies the germs at every atom, terminal raws
included. Source: 04-calculus.tex:223–241. -/
theorem derivCoherence (D : PacketData C) (K : DerivativeConstruction C S slot) :
    ∃ order : ℕ, Nonempty (PacketCoherence K.core order (derivPlan D K)) :=
  ⟨0, ⟨PacketCoherence.ofPrimitiveLiftInjective K.core 0 (derivPlan D K) K.primitiveLift_injective⟩⟩

end Hilbert16.IndependentDerivatives
