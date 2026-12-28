import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.BoundedCase
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.TerminalIdentity.LargeCase
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixTransitionDefs
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Terminal coefficients as extractions at the last band -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The terminal coefficients of the additive jet are the extractions at the last band: the
coefficient of the canonical terminal array at the exponent `ν` is the germ at the base point of
the prefix value at band `m` and label `ν` (the last branch of `additivePrefixValue`: the finite
double formal terms of a primary inner clock, the bounded formal terms of an ordinary one), read as
a function of the ordinary variables. The terminal array is the germ sum of the formal monomials of
`AdditiveATerminalData` (`TerminalArray.lean:192`); the prefix value at band `m` is the sum over the
prefactor terms of the Taylor coefficients of its kernel at the zero point of the geometric
presentation times the factors of the matched small arguments. Both expand the same functions of
the clocks under the same presentation (charge shifts, rational powers through their unit parts,
logarithms, the analytic generators), so they agree coefficientwise.
This is the additive analogue of `layerExtractedArray_coeff_eq`
(`OneRateLayers/Pending/LeafBridgeAssembly.lean:649`).
Source: `06-additive.tex:1173–1252,1366–1434,1713–1748`; `07-regular.tex:433–509`. -/
theorem additiveTerminalArray_coeff_eq_prefixValue (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D) (word : List (Fin a))
    (sign : Bool) (ν : Space m) :
    ((additiveATerminalArray X.terminal G word) sign).coeff (exponentOfCoordinates m ν) =
      ordinaryGermAt b (fun t => additivePrefixValue hmodel X G word sign m le_rfl ν
        (Fin.append (complexify t) (fun _ => (1 : ℂ)))) := by
  cases hc : G.clockExpression 0 with
  | primary r0 => exact additiveTerminal_coeff_primary hmodel X G hc word sign ν
  | ordinary v => exact additiveTerminal_coeff_ordinary hmodel X G hc word sign ν

end Hilbert16.AdditiveA
