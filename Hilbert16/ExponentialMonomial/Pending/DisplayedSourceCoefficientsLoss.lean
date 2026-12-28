import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.ExponentialMonomial.DisplayedSourceCoefficients
import Hilbert16.ExponentialMonomial.DisplayedSourceFormulas
import Hilbert16.ExponentialMonomial.DisplayedSourcePoints
import Hilbert16.ExponentialMonomial.DisplayedTermConst
import Hilbert16.ExponentialMonomial.FormulaBaseSources
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.DisplayedSourceFactorUniformLoss
import Hilbert16.ExponentialMonomial.TaylorRaws
import Hilbert16.ExponentialMonomial.TaylorSourceGerms
import Hilbert16.PacketCalculus.CurrentMonomial
import Hilbert16.PacketCalculus.FormalRateTranslation
/-! # A common loss bound for global coefficients at original source indices -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

/-- Use displayedSourceFactors_uniformLoss to choose both affine constants
before all loss levels, members, labels and point realizations. An active point is
in the original band, so the coefficient uses points z hz. List.get_mem
admits its literal coefficient, and the point data supply the same lift and
input membership. The source is exactly D.baseIndex q throughout.
Source: 04-calculus.tex:407–452. -/
theorem displayedSourceCoefficients_uniformLoss {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : PacketCore Tag F n b) (gamma : Space m)
    (scaleCoeff : Bool → (j : Fin m) → LaterRate j → ComplexOrdinaryGerm b)
    (scaleRep : ∀ sign j i, OrdinaryCoefficient n b (scaleCoeff sign j i))
    {R Q : PacketRequest m n k b}
    (h_src : (displayedSourceRequest F C gamma scaleCoeff scaleRep R).Refines Q)
    {ι : Type} (A : ControlledPacketTests F b Q ι)
    (E : ∀ i, PacketEvaluation C (A.test i)) (B : DifferentiatedPacketBounds A E) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ K' : ℝ, 0 ≤ K' ∧
      ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c → ∀ H : RateThreshold m,
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData eta c H →
      ∀ (i : ι) (sign : Bool) (band : Fin m) (alpha : Space band.val),
      (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).RequestedMainLabel
        sign ⟨band.castSucc, alpha⟩ →
      ∀ (word : List (ComplexDerivativeSlot (n + k))),
      word ∈ (displayedMergeRequest F C gamma scaleCoeff scaleRep R Q).derivatives →
      ∀ (direction : DefectDirection (n + k))
        (D : FormulaBaseSourceData B.toUniformPacketBounds i sign band
          (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word) direction)
        (points : ∀ (z : ℂ), z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha →
          DisplayedSourcePointData (E i) gamma sign band alpha z)
        (q : D.Index) (z : ℂ), z ∈ (D.baseIndex q).active →
        H.Ready (A.test i).path z.re →
        logPlusNorm (displayedSourceCoefficient (E i) gamma sign band alpha points word q.1 z) ≤
          K * (eta * (D.baseIndex q).term.cost z + c) + K' := by
  obtain ⟨K, hK1, K', hK'0, hK⟩ :=
    displayedSourceFactors_uniformLoss C gamma scaleCoeff scaleRep h_src A E B
  refine ⟨K, hK1, K', hK'0, ?_⟩
  intro eta c heta hc H hB i sign band alpha hlabel word hword direction D points q z hz hH
  classical
  by_cases hzroom : z ∈ displayedSourcePaidRegion (C := C) (γ := gamma) (σ := scaleCoeff)
          (ρ := scaleRep) (R := R) (T := A.test i) B.threshold sign band alpha
  case neg =>
    have cost := (D.baseIndex q).term.cost_positive z
      (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz)
      (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2
    have right : 0 ≤ K * (eta * (D.baseIndex q).term.cost z + c) + K' :=
      add_nonneg (mul_nonneg (zero_le_one.trans hK1)
        (add_nonneg (mul_nonneg heta cost.le) hc)) hK'0
    simpa only [displayedSourceCoefficient, dite_eq_right hzroom, logPlusNorm, norm_zero,
      max_eq_left zero_le_one, Real.log_one] using right
  have hterm : (formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word)[q.1] ∈
      formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word :=
    List.get_mem _ q.1
  have hbound := hK eta c heta hc H hB sign band alpha hlabel word hword (D.baseIndex q) rfl rfl
    (points z hzroom).room (points z hzroom).realization (points z hzroom).same_lift
    ((formulaSourceExpansion (sourceDisplayedFormula C gamma sign band alpha) word)[q.1])
    hterm z hz hH hzroom.2 (points z hzroom).input_mem
  rw [displayedSourceCoefficient]
  rw [dite_eq_left hzroom]
  exact hbound

end Hilbert16.ExponentialMonomial
