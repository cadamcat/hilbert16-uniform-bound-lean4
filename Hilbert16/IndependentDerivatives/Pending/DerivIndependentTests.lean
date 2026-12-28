import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
/-!
# Independent anchor tests of the derivative core

Source: 03-separation.tex:78–112; 04-calculus.tex:34–77,95–127,223–241.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Take the subspace anchor construction with no linear constraints.
This retains the common threshold of the differentiated family.
Source: 03-separation.tex:91–112,1335–1354 and 04-calculus.tex:46–77,356–402. -/
theorem derivIndependentTests (D : PacketData C) (K : DerivativeConstruction C S slot)
    (R : PacketRequest m n k b) (targets : PacketTargets K.core (derivPlan D K R).working) :
    Nonempty (IndependentAnchorTests targets (derivPlan D K R).comparisons) := by
  obtain ⟨I, _⟩ := derivSubspaceProduce D K 0 Fin.elim0 R targets (fun _ e => e.elim0)
  exact ⟨I⟩

end Hilbert16.IndependentDerivatives
