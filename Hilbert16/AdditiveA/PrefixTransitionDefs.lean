import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBands
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixValues
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-!
# Values of the additive raw functions and of their transitions

Every raw function of the additive jet with the prefix data `additivePrefixData_mk` has one value
on all its local representatives (each is a `holomorphicLiftedFunction` or the prefix value): the
central function at the root and up to the outer leading node, zero at absent labels, the terminal
ordinary coefficient at the last band, and the prefix value `additivePrefixValue` after the leading
node. The transition at a prefix is that value minus the children's values times their extracted
exponentials `exp (-a Z_j)`, whose scale `Z_j` is single-valued.
Source: `06-additive.tex:1209–1434`; `07-regular.tex:433–509`.
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- The value of the raw function of the additive jet at a label, on the chart: the cases of
`additiveRaw` and `additivePrefixRaw`. -/
def additiveRawFun (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (sign : Bool) (α : PacketLabel m) :
    ComplexSpace (n + k) → ℂ := by
  classical
  exact if α.1 = 0 then fun x => X.jet word ((additiveChartData G).clock0Val x)
      ((additiveChartData G).clock1Val x) ((additiveChartData G).boundedOrd (complexOrdinaryPart x))
    else if labelAbsent_local (additiveTree X G word (additivePrefixData_mk hmodel X G word))
        sign α then fun _ => 0
    else if h : α.1 = Fin.last m then fun x =>
      (flagCoefficient_local (((additiveTree X G word (additivePrefixData_mk hmodel X G word)).array
        sign).coeff (exponentOfCoordinates m (leafExponent_local α h)))).value
          (complexOrdinaryPart x)
    else if α.1.val ≤ (additiveOuterLeadNode hmodel G).val then fun x =>
      X.jet word ((additiveChartData G).clock0Val x) ((additiveChartData G).clock1Val x)
        ((additiveChartData G).boundedOrd (complexOrdinaryPart x))
    else additivePrefixValue hmodel X G word sign α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2

/-- The value of the transition remainder of the additive jet at a transition request with a
finite set of extracted children. -/
def additiveTransitionFun (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (word : List (Fin a)) (t : TransitionRequest m)
    (terms : Finset ℝ) (x : ComplexSpace (n + k)) : ℂ :=
  additiveRawFun hmodel X G word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x -
    ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (additiveChartExtension G) x t.band) *
      additiveRawFun hmodel X G word t.sign (PacketLabel.child t.band t.prefixValues c) x

end Hilbert16.AdditiveA
