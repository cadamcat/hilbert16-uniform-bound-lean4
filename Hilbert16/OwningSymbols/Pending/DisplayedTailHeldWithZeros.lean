import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.MonomialSubtreeCore
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.DisplayedTailDemandLaws
import Hilbert16.OwningSymbols.Pending.PreparedPrefixAtOrBeyond
import Hilbert16.OwningSymbols.Tails
import Hilbert16.PacketCalculus.BandMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # Held demands of the displayed monomial tail

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.ExponentialMonomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected displayed subtree reads the actual Taylor occurrences, with
its fixed earlier zero items supplied by the packet core. -/
theorem displayedMonomialTailCoreOf_heldWithZeros (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (positive : 0 < p.val) (γ : Space m) (zero : ∀ j : Fin m, j.val < p.val → γ j = 0)
    (scale : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j l, OrdinaryCoefficient n b (scale sign j l)) :
    (displayedMonomialTailCoreOf C D p positive γ zero scale scaleRep).HeldWithZeros :=
  PacketTailCore.heldWithZeros_of_displayedDemand _ γ zero scale scaleRep (fun _ _ => rfl)

/-- At every earlier zero prefix, the displayed subtree's items reaching
that depth agree with the parent band. -/
theorem displayedMonomialTailCoreOf_preservesZeroAtOrBeyond (C : PacketCore Tag F n b) (D : PacketData C)
    {j p : Fin m} (earlier : j ≤ p) (positive : 0 < p.val) (γ : Space m)
    (zero : ∀ a : Fin m, a.val < p.val → γ a = 0)
    (scale : Bool → (l : Fin m) → LaterRate l → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign l h, OrdinaryCoefficient n b (scale sign l h)) :
    (displayedMonomialTailCoreOf C D p positive γ zero scale scaleRep).PreservesRequestPrefixAtOrBeyond j 0 :=
  PacketTailCore.preservesZeroAtOrBeyond_of_displayedDemand _ earlier γ zero scale scaleRep (fun _ _ => rfl)

#print axioms displayedMonomialTailCoreOf_heldWithZeros
#print axioms displayedMonomialTailCoreOf_preservesZeroAtOrBeyond

end Hilbert16.IndependentDerivatives
