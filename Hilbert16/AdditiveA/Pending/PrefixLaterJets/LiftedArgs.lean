import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The charge arguments in lifted logarithms -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The five analytic small arguments written in lifted logarithms `λ` of `q` and `Λ` of `Q`:
`(q/Q)^{1/d}`, `(q/Q)^{1/d} (Λ − λ)`, `Q^{-1/d} Λ`, `Q^{-1/d} λ`, `q^{-1/d} λ`, with the powers `e^{x/d}` of the lifted
logarithms. Source: `06-additive.tex:1211–1252,1316–1320`. -/
def liftedChargeArguments (d : ℕ) (lq lQ : ℂ) : Fin 5 → ℂ :=
  ![Complex.exp ((lq - lQ) / d), Complex.exp ((lq - lQ) / d) * (lQ - lq),
    Complex.exp (-lQ / d) * lQ, Complex.exp (-lQ / d) * lq, Complex.exp (-lq / d) * lq]

/-- The lifted logarithm of the outer clock at the geometric point of an input. -/
def outerLiftedLog (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k)) : ℂ :=
  outerLeadLog hmodel G x + Complex.log (1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x))

/-- The lifted logarithm of a primary inner clock at the geometric point of an input. -/
def innerLiftedLog (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (r0 : Fin G.primaryCount) (x : ComplexSpace (n + k)) : ℂ :=
  innerLeadLog G r0 x + Complex.log (1 + additiveThetaInner G (additiveGeomPoint hmodel X G x))

end Hilbert16.AdditiveA
