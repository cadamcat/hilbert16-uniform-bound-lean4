import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.AngularRetainedDerivativeEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeKeptEstimates
import Hilbert16.CleanRoom.Calculus.DerivativeListRule
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePrecision
import Hilbert16.CleanRoom.Calculus.RetainedSymbolsListItems
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
/-! # Precise retained derivatives at the actual list answers -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.IndependentDerivatives Hilbert16.OwningSymbols Hilbert16.OrdinaryPacketPackages
open Hilbert16.PacketCalculus
open Hilbert16.RetestCompatibility.DerivativePassive

namespace DerivativeRule

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}

/-- The rates returned by the operand map of the derivative on the selected data. -/
theorem retainedOperandMap_with_precision {P : FrameAtom C} {D : PacketData P.core}
    {slot : ComplexDerivativeSlot (n + k)} (dependent : DependentListItemsRead P.core D) :
    (retainedOperandMap (slot := slot) dependent).EstimatesWithPrecision
      (fun R O source join source' join' =>
        retainedDerivativeFactor (bands_positive P) D slot R O * source ≤ source' ∧ join' = join) := by
  intro ι R O paid A E growth B grows side
  exact retainedKeptEstimates_withRates (slot := slot) R O paid A E growth B grows side

#print axioms retainedOperandMap_with_precision

end DerivativeRule

end Hilbert16.CleanRoom.JointGrowth
