import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.Pending.PrefixLaterJets.LiftedArgs
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.InvClockPoint
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.OuterBins
import Hilbert16.AdditiveA.Pending.PrefixLeadJets.ThetaQPoint
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # The inverse outer clock at the geometric point in the lifted logarithm -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- At the geometric point of an input with small outer unit perturbation, the inverse outer clock of the slots is
`e^{-Λ}` for the lifted logarithm `Λ` of the outer clock, and `e^Λ` is the outer clock.

Proof sketch: `outerLiftedLog = outerLeadLog + log (1 + Θ_Q)` (`LiftedArgs.lean`), `exp (log (1 + Θ_Q)) = 1 + Θ_Q` (`1 + Θ_Q ≠ 0` from
`‖Θ_Q‖ < 1`, `Complex.exp_log`), and `1 + Θ_Q(geom) = chartClock1Val G x · exp (−outerLeadLog)` (`one_add_additiveThetaQ_geomPoint`,
`Pending/PrefixLeadJets/ThetaQPoint.lean`), so `exp Λ = chartClock1Val G x` (`Complex.exp_add`); then `invClockQ_geomPoint`
(`Pending/PrefixLeadJets/InvClockPoint.lean`) and `Complex.exp_neg`. Source: `06-additive.tex:1316–1320`. -/
theorem invClockQ_geomPoint_lifted (hmodel : IsAdditiveModel model) (X : AdditiveChargeData K model)
    (G : PrimitiveFlagMap model D) (x : ComplexSpace (n + k))
    (hθ : ‖additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x)‖ < 1) :
    Complex.exp (outerLiftedLog hmodel X G x) = chartClock1Val G x ∧
      invClockQ hmodel X G (additiveGeomPoint hmodel X G x) = Complex.exp (-outerLiftedLog hmodel X G x) := by
  have hne : 1 + additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x) ≠ 0 := by
    intro h
    have hΘ : additiveThetaQ hmodel G (additiveGeomPoint hmodel X G x) = -1 := by
      linear_combination h
    rw [hΘ] at hθ
    norm_num at hθ
  have hexp : Complex.exp (outerLiftedLog hmodel X G x) = chartClock1Val G x := by
    have hE : Complex.exp (outerLeadLog hmodel G x) * Complex.exp (-outerLeadLog hmodel G x) = 1 := by
      rw [← Complex.exp_add]
      simp
    unfold outerLiftedLog
    rw [Complex.exp_add, Complex.exp_log hne, one_add_additiveThetaQ_geomPoint hmodel X G x]
    linear_combination (chartClock1Val G x) * hE
  refine ⟨hexp, ?_⟩
  rw [invClockQ_geomPoint hmodel X G x, Complex.exp_neg, hexp]

end Hilbert16.AdditiveA
