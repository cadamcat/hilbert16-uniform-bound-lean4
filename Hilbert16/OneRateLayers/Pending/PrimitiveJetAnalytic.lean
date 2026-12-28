import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-!
# Real analyticity of a primitive jet along a flag map
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

variable {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
  {model : PrimitiveCertificate K} {C : RealFlagCoordinates F n b}

private theorem independentJet_analyticOnNhd {d : ℕ} {U : Set (Space d)}
    (hU : IsOpen U) (word : List (Fin d)) (f : Space d → ℝ)
    (hf : AnalyticOnNhd ℝ f U) :
    AnalyticOnNhd ℝ (independentJet word f) U := by
  induction word with
  | nil => exact hf
  | cons j rest ih =>
      dsimp [independentJet]
      have hderiv : AnalyticOnNhd ℝ
          (fun x => fderiv ℝ (independentJet rest f) x) U :=
        ih.fderiv_of_isOpen hU
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).comp_analyticOnNhd hderiv

/- Proof sketch. `independentJet word K.transfer` is analytic on `K.domain` (induction on `word` as in `analytic_independentJet_analyticAt`, TerminalRecords/TerminalFiniteKernelRegimes.lean:99, or reprove: `fderiv` of an analytic function is analytic, evaluation at a fixed vector is continuous linear). Compose with `A.arguments_analytic` and `A.admitted`, then with `Complex.ofRealCLM`. -/
/-- The complexified kernel jet along an admitted flag map is real analytic on the chart domain. -/
theorem analyticOnNhd_primitiveJet (A : PrimitiveFlagMap model C) (word : List (Fin a)) :
    AnalyticOnNhd ℝ (fun x : Space (n + k) => (independentJet word K.transfer (A.arguments x) : ℂ))
      C.domain := by
  have hjet : AnalyticOnNhd ℝ (independentJet word K.transfer) K.domain :=
    independentJet_analyticOnNhd K.domain_open word K.transfer K.transfer_analytic
  have hcompose : AnalyticOnNhd ℝ
      (fun x : Space (n + k) => independentJet word K.transfer (A.arguments x)) C.domain :=
    hjet.comp A.arguments_analytic (by
      intro x hx
      exact A.admitted x hx)
  exact AnalyticOnNhd.comp (Complex.ofRealCLM.analyticOnNhd Set.univ) hcompose
    (Set.mapsTo_univ _ _)

end Hilbert16.OneRateLayers
