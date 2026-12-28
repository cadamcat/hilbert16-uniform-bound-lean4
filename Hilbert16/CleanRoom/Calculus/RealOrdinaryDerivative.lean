import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RealCentralDerivative
import Hilbert16.EliminationCharts.SegmentTaylor
import Hilbert16.OrdinaryProducers.DifferentiatedCoefficient
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # The real ordinary derivative and its exponent-zero coefficient -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology ContDiff

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (P : RealPacketField Tag F n b)

/-- A real ordinary derivative preserves positivity and differentiates
the prescribed exponent-zero germ of the same original scalar.
Source: `04-calculus.tex:356–402,561–586`. -/
theorem derivativeRealField_zero_coefficient {S : OwningDerivativeSymbols P.core} (i : Fin n)
    (J : IndependentDerivativePacket P.core S (Fin.castAdd k i, false))
    (positive : P.Positive) (limit : Space n → ℝ) (analytic : AnalyticAt ℝ limit b)
    (sign : Bool) (coefficient : (P.core.tree.array sign).coeff 0 = realCoefficientGerm limit analytic) :
    ((derivativeRealField P J).core.tree.array sign).coeff 0 =
      realCoefficientGerm (ambientJet [i] limit) (Hilbert16.EliminationCharts.analyticAt_ambientJet analytic [i]) := by
  change (J.core.tree.array sign).coeff 0 = _
  rw [Hilbert16.OrdinaryProducers.independentDerivative_zero_coefficient positive S _ J sign, coefficient]
  exact Hilbert16.OrdinaryProducers.coefficientSlotDerivative_real_ordinary limit analytic i

#print axioms derivativeRealField_zero_coefficient

end Hilbert16.CleanRoom
