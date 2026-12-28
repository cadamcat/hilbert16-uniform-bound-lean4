import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Tools.RetestConstantLaterData
import Hilbert16.IndependentDerivatives.SourceControls.ConstTailTransport
import Hilbert16.IndependentDerivatives.SourceControls.Pending.ConstTailFactors
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.TailConst
import Hilbert16.OwningSymbols.Tails
/-! # Canonical transition sources for constant operational coefficients -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.IndependentDerivatives
open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
open private constTailTrunc constTailTransition constTailBounds from Hilbert16.OwningSymbols.Pending.TailConst

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem truncation_eq_of_cutoff_eq {T : PacketTree m n b} {sign : Bool} {j : Fin m}
    {α : Space j.val} {M : ℝ} {P Q : PrefixTruncation T sign j α M}
    (same : P.cutoff = Q.cutoff) : P = Q := by
  obtain ⟨cp,dp,tp,ep⟩ := P
  obtain ⟨cq,dq,tq,eq⟩ := Q
  change cp = cq at same
  subst cq
  have terms : tp = tq := by
    apply Finset.ext
    intro a
    rw [ep a,eq a]
  subst tq
  rfl

/-- The selected constant uses its canonical cutoffs on the same bound
witness with the original source precision. -/
theorem constTail_sourceTruncated (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (π : Space p.val) (c : ℂ) :
    SourceTruncatedTailFactorTransport (constTailCoreOf C D p π c) (fun _ => 1) := by
  intro R hR hG W hW ι A E B K hK hside
  have back : R.backstep ≤ W.backstep := hW.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨constTailBoundsOf C p π c R hR A E B back,
    constTailBoundsOf_factor_output C p π c R hR A E B back,?_⟩
  intro t ht
  apply truncation_eq_of_cutoff_eq
  rfl

#print axioms constTail_sourceTruncated

end Hilbert16.IndependentDerivatives
