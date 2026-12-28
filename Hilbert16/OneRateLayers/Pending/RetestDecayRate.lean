import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.FlagSum
import Hilbert16.OneRateLayers.Pending.OrdinaryAnalytic
import Hilbert16.OneRateLayers.Pending.RetestMonomial
import Hilbert16.OneRateLayers.Pending.RetestMul
import Hilbert16.OneRateLayers.Pending.RetestPrimaryClock
import Hilbert16.OneRateLayers.RetestGerm
import Hilbert16.OneRateLayers.RetestTransport
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FlagInsertion
/-!
# Clock exponentials at real rates along a retest
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint
open Hilbert16.Retest (CoefficientArray FlagExponent PrefixLeftFinite)

variable {m n k m' n' k' : ℕ} {F : FlagSignature m k} {F' : FlagSignature m' k'}
  {b : Space n} {b' : Space n'} {D : RealFlagCoordinates F n b} {D' : RealFlagCoordinates F' n' b'}

/- The inserted coordinates of a scaled vector are the scaled inserted coordinates. -/
private theorem inserted_exponent_smul
    {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'}
    (R : PrimitiveRetest A A') (ρ : ℝ) (c : Space m) :
    exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m (ρ • c))) =
      ρ • exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c)) := by
  funext j'
  by_cases hj : j' ∈ Set.range R.oldNode
  · obtain ⟨i, rfl⟩ := hj
    rw [R.exponent_coordinates (ρ • c) i, Pi.smul_apply, Pi.smul_apply,
      R.exponent_coordinates c i]
  · rw [R.exponent_zero_elsewhere (ρ • c) j' hj, Pi.smul_apply,
      R.exponent_zero_elsewhere c j' hj, smul_zero]

/- Proof sketch. As `retestTransport_formalDecay` (`ExtractedDescent.lean`) with the rate `ρ`. Let `hc, ho` be `retest_primary_clock R j hr hr'`; `rw [hr, hr']`, unfold `formalDecayRate`, `retestTransport_mul`, `retestTransport_monomial`. The inserted exponent of `ρ • c` is `ρ • ι c` with `ι c = exponentCoordinates m' (R.insertion.map (exponentOfCoordinates m c))`: compare coordinates with `funext j'`; for `j' = R.oldNode i` both sides are `ρ * c i` (`R.exponent_coordinates`), otherwise both are `0` (`R.exponent_zero_elsewhere`); then `← hc`. The constant factor: `retestTransport_flagConstant` with analyticity from `analyticAt_ofReal_exp ((A.primary r).ordinary.analytic b D.ordinary_contains) (-ρ)` (as in `retestTransport_formalDecay`, `simpa` with `neg_mul`/`mul_comm`) and the agreement `ho x hx`. -/
/-- A retest carries the exponential of a primary clock at any real rate to that of the new clock.
Source: `08-mixed.tex:12–24,1381–1408`. -/
theorem retestTransport_formalDecayRate {a : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
    {A : PrimitiveFlagMap model D} {A' : PrimitiveFlagMap model D'} (R : PrimitiveRetest A A')
    (sign : Bool) (j : Fin 2) {r : Fin A.primaryCount} {r' : Fin A'.primaryCount}
    (hr : A.clockExpression j = .primary r) (hr' : A'.clockExpression j = .primary r') (ρ : ℝ) :
    retestTransport R.toRetestCoordinates sign (formalDecayRate D (A.clockExpression j) ρ) =
      formalDecayRate D' (A'.clockExpression j) ρ := by
  obtain ⟨hc, ho⟩ := retest_primary_clock R j hr hr'
  rw [hr, hr']
  simp only [formalDecayRate]
  have hg : AnalyticAt ℝ (fun t => (Real.exp (-(ρ * (A.primary r).ordinary.value t)) : ℂ)) b := by
    simpa [neg_mul] using
      (analyticAt_ofReal_exp ((A.primary r).ordinary.analytic b D.ordinary_contains) (-ρ)).2
  have hg' : AnalyticAt ℝ (fun t => (Real.exp (-(ρ * (A'.primary r').ordinary.value t)) : ℂ)) b' := by
    simpa [neg_mul] using
      (analyticAt_ofReal_exp ((A'.primary r').ordinary.analytic b' D'.ordinary_contains) (-ρ)).2
  rw [retestTransport_mul, retestTransport_monomial,
    inserted_exponent_smul R ρ (A.primary r).coefficient, ← hc,
    retestTransport_flagConstant R.toRetestCoordinates sign hg hg' (fun x hx => by rw [ho x hx])]

end Hilbert16.OneRateLayers
