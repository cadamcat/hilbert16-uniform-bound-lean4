import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.BackgroundSeries
import Hilbert16.OwningSymbols.ExpBackgroundDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.Pending.BackgroundExponentialBandLaws
import Hilbert16.OwningSymbols.Pending.BandTailHeldWithZeros
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Pending.RetainedExponentialPrefixes
import Hilbert16.OwningSymbols.Pending.SeriesHeldWithZeros
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
/-! # Held preparation of the retained background exponential

Source: 03-separation.tex:132–147 and 04-calculus.tex:141–158,280–304,315–354.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The selected exponential uses the held laws of the last-band leaf
and of the finite product of the later coefficient and the positive increment. -/
theorem retainedExpCoef_heldWithZeros (C : PacketCore Tag F n b) (D : PacketData C)
    (p : Fin m) (positive : 0 < p.val) (l : Fin m) :
    (retainedExpCoef C D p positive l).HeldWithZeros := by
  change (retainedExpCoef C D p positive l).tail.HeldWithZeros
  by_cases last : p.val + 1 = m
  · change (retainedExpWithSources C D p positive l).val.HeldWithZeros
    rw [retainedExpWithSources.eq_def, dif_pos last]
    exact expBackgroundLastTailCoreOf_heldWithZeros C D p l positive last
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    have earlier : p ≤ nextBand p hp := Fin.le_iff_val_le_val.mpr (Nat.le_succ p.val)
    have later := retainedExpCoef_heldWithZeros C D (nextBand p hp) (Nat.succ_pos _) l
    rw [retainedExpCoef_step_tail C D p positive hp l]
    exact expBackgroundBandTail_heldWithZeros C D p hp positive l _ _ rfl
      (retainedExpCoef_preservesZeroRequestPrefix C D (Nat.succ_pos _) earlier l) later
termination_by m - p.val
decreasing_by
  have := p.isLt
  omega

#print axioms retainedExpCoef_heldWithZeros

end Hilbert16.RetestCompatibility.DerivativePassive
