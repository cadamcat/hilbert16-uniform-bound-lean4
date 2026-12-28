import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Pending.ExponentInsertNeg
import Hilbert16.OneRateLayers.Pending.OrdinaryAnalytic
import Hilbert16.OneRateLayers.Pending.RetestMonomial
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.RetestGerm
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FlagInsertion
/-!
# The retest transport of the formal exponential of a primary clock
-/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/-- A retest carries the formal exponential of a primary clock to that of the new clock. -/
theorem retestTransport_formalGrowth {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (sign : Bool) (j : Fin 2) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (hr : A.clockExpression j = .primary r) (hr' : A'.clockExpression j = .primary r') :
    retestTransport R.toRetestCoordinates sign (formalGrowth D (A.clockExpression j)) =
      formalGrowth D' (A'.clockExpression j) := by
  obtain ⟨hc, ho⟩ := retest_primary_clock R j hr hr'
  rw [hr, hr']
  simp only [formalGrowth]
  have hg : AnalyticAt ℝ (fun t => (Real.exp ((A.primary r).ordinary.value t) : ℂ)) b := by
    simpa using (analyticAt_ofReal_exp ((A.primary r).ordinary.analytic b D.ordinary_contains) 1).2
  have hg' : AnalyticAt ℝ (fun t => (Real.exp ((A'.primary r').ordinary.value t) : ℂ)) b' := by
    simpa using
      (analyticAt_ofReal_exp ((A'.primary r').ordinary.analytic b' D'.ordinary_contains) 1).2
  rw [retestTransport_mul, retestTransport_monomial, exponentCoordinates_insert_neg, ← hc,
    retestTransport_flagConstant R.toRetestCoordinates sign hg hg' (fun x hx => by rw [ho x hx])]

end Hilbert16.AdditiveA
