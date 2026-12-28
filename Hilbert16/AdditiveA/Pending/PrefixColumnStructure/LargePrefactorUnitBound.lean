import Hilbert16.AdditiveA.ChargeChart
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.PrefixBallDefs
import Hilbert16.AdditiveA.PrefixShifts
import Hilbert16.AdditiveA.PrefixShiftsBase
import Hilbert16.AdditiveA.TerminalArray
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
/-! # Bounds for large-clock unit prefactors -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers

variable {a m n k : ℕ} {K : ScalarKernel a} {model : PrimitiveCertificate K}
  {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}

/-- Write the unit prefactor as a function of the two corrections and the
ordinary point. The corrections lie in `closedBall 0 (3/32)` and the
ordinary point in `closedBall (complexify b) (3/2 * additiveOrdRadius X G)`.
Their product is compact and lies in the domain of all ordinary backgrounds.
The expressions `log (1 + theta)` and `unitPower alpha theta` are continuous
there since `norm theta <= 3/32 < 1/2`. Products and fixed powers are
continuous, so `IsCompact.exists_bound_of_continuousOn` supplies the bound;
take its maximum with zero and substitute the actual corrections.
Source: `06-additive.tex:1209–1252,1436–1450`. -/
theorem exists_largePrefactorUnit_bound (hmodel : IsAdditiveModel model)
    (X : AdditiveChargeData K model) (G : PrimitiveFlagMap model D)
    (r₀ : Fin G.primaryCount) (π : ℤ × ℤ × ℕ × ℕ) (uExp vExp : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ y ∈ additiveGeomMidRoom hmodel X G,
        ‖largePrefactorUnit hmodel X G r₀ π uExp vExp y‖ ≤ M := by
  have hRpos : 0 < additiveOrdRadius X G := additiveOrdRadius_pos X G
  -- The chart backgrounds are analytic on the chart domain, which contains the ordinary
  -- domain `additiveGeomOrdDomain X G`, a ball of radius twice the ordinary radius.
  have hsub : additiveGeomOrdDomain X G ⊆ (additiveChartExtension G).domain :=
    fun w hw => (additiveGeomOrdDomain_subset_target X G hw).1.1.1.1.1
  -- The parameter set: the two corrections in `closedBall 0 (3/32)` and the ordinary point
  -- in the closed ball of radius `3/2` times the ordinary radius. It is compact.
  let K : Set (ℂ × ℂ × ComplexSpace n) :=
    Metric.closedBall (0 : ℂ) (3 / 32) ×ˢ
      (Metric.closedBall (0 : ℂ) (3 / 32) ×ˢ
        Metric.closedBall (complexify b) (3 / 2 * additiveOrdRadius X G))
  have hKc : IsCompact K :=
    (isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hKdom : ∀ p ∈ K, p.2.2 ∈ (additiveChartExtension G).domain := by
    intro p hp
    apply hsub
    exact Metric.closedBall_subset_ball (by linarith) hp.2.2
  have hbg : ∀ u : Fin m, ContinuousOn
      (fun p : ℂ × ℂ × ComplexSpace n => (additiveChartExtension G).background p.2.2 u) K :=
    fun u => ((additiveChartExtension G).background_analytic u).continuousOn.comp
      (continuous_snd.comp continuous_snd).continuousOn fun p hp => hKdom p hp
  -- `1 + θ` lies in the slit plane because `‖θ‖ ≤ 3/32 < 1/2` on `K`.
  have hlogT : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n => Complex.log (1 + p.1)) K :=
    ContinuousOn.clog (by fun_prop) fun p hp =>
      slitPlane_one_add_of_norm_lt_half
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.1) (by norm_num))
  have hlogS : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n => Complex.log (1 + p.2.1)) K :=
    ContinuousOn.clog (by fun_prop) fun p hp =>
      slitPlane_one_add_of_norm_lt_half
        (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.2.1) (by norm_num))
  have hA : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      Complex.exp ((((π.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * Complex.log (1 + p.1))) K :=
    (continuousOn_const.mul hlogT).cexp
  have hB : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      Complex.exp ((((π.2.1 : ℝ) / (X.denominator : ℝ) : ℝ) : ℂ) * Complex.log (1 + p.2.1))) K :=
    (continuousOn_const.mul hlogS).cexp
  have hI : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      (Real.log ((G.primary r₀).coefficient (primaryLead (G.primary r₀))) : ℂ) +
        (additiveChartExtension G).background p.2.2 (primaryLead (G.primary r₀)) +
        Complex.log (1 + p.1)) K :=
    (continuousOn_const.add (hbg _)).add hlogT
  have hQ : ContinuousOn (fun p : ℂ × ℂ × ComplexSpace n =>
      (Real.log (additiveOuterLeadCoeff hmodel G) : ℂ) +
        (additiveChartExtension G).background p.2.2 (additiveOuterLeadNode hmodel G) +
        Complex.log (1 + p.2.1)) K :=
    (continuousOn_const.add (hbg _)).add hlogS
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    (((hA.mul hB).mul (hI.pow uExp)).mul (hQ.pow vExp))
  refine ⟨max C 0, le_max_right _ _, fun y hy => ?_⟩
  have hmem : (additiveThetaInner G y, additiveThetaQ hmodel G y, y.2) ∈ K :=
    ⟨mem_closedBall_zero_iff.mpr hy.2.2.1, mem_closedBall_zero_iff.mpr hy.2.1,
      Metric.ball_subset_closedBall hy.1⟩
  have hbound := hC _ hmem
  simp only [Pi.mul_apply, Pi.pow_apply] at hbound
  unfold largePrefactorUnit unitPower unitLogFactorInner unitLogFactorQ
  exact le_trans hbound (le_max_left _ _)

end Hilbert16.AdditiveA
