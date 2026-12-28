import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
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
import Hilbert16.OwningSymbols.Pending.ArithmeticDemandUnderPrefix
import Hilbert16.OwningSymbols.Pending.BackgroundExponentialBandLaws
import Hilbert16.OwningSymbols.Pending.ExpBackgroundLast
import Hilbert16.OwningSymbols.Pending.LastExponentialRequestPrefixes
import Hilbert16.OwningSymbols.Pending.RequestUnderPrefix
import Hilbert16.OwningSymbols.TailAlgebra
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RecursiveExponential
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedExponential
/-! # Common zero prefixes of the retained background exponential

Source: 04-calculus.tex:141–158,280–304,315–390.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

theorem retainedExpCoef_preservesZeroRequestPrefix (C : PacketCore Tag F n b) (D : PacketData C)
    {j p : Fin m} (hp0 : 0 < p.val) (earlier : j ≤ p) (l : Fin m) :
    (retainedExpCoef C D p hp0 l).tail.PreservesRequestPrefix j 0 := by
  by_cases last : p.val + 1 = m
  · change (retainedExpWithSources C D p hp0 l).val.PreservesRequestPrefix j 0
    rw [retainedExpWithSources.eq_def, dif_pos last]
    exact fun _ _ input => lastExpDemand_underZeroPrefix C l earlier input
  · have hp : p.val + 1 < m := by have := p.isLt; omega
    rw [retainedExpCoef_step_tail C D p hp0 hp l]
    have next : j ≤ nextBand p hp := Fin.le_iff_val_le_val.mpr
      ((Fin.le_iff_val_le_val.mp earlier).trans (Nat.le_succ p.val))
    exact expBackgroundBandTail_preservesZeroRequestPrefix C D hp hp0 earlier l _ _ rfl
      (retainedExpCoef_preservesZeroRequestPrefix C D (Nat.succ_pos p.val) next l)
termination_by m - p.val
decreasing_by
  have := p.isLt
  omega

#print axioms retainedExpCoef_preservesZeroRequestPrefix

end Hilbert16.RetestCompatibility.DerivativePassive
