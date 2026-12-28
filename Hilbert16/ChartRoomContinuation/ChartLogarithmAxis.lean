import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.Assembly
import Hilbert16.FlagPaths.CxValues
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.PathSupply.Pending.ChartLogSmooth
/-! # The real axis of a selected chart determination -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates
open scoped Topology

open private chartLogIterate_analyticAt from Hilbert16.OneRateLayers.PathSupply.Pending.ChartLogSmooth

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
  {R : PacketRequest m n k b} {t : PacketTest F n b R} (I : InterpolatedMember E t)

local notation "D" => chartDetermination E t.path I.formula.test.value
  I.formula.test.domain I.formula.test.domain_open I.formula.test.holomorphic

/-- The selected determination is holomorphic on the entire ordinary
interpolation strip and agrees with the real reference logarithm after the
path start. Source: `02-flags.tex:338–364,389–398`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_logarithm_axis :
    (D).domain = interpolationStrip 1 ∧
      (∀ j, AnalyticOnNhd ℂ ((D).logarithm j) (interpolationStrip 1)) ∧
      ∀ j (u : ℝ), t.path.start < u → (D).logarithm j (u : ℂ) = (t.path.referenceLog j u : ℂ) := by
  have formulaDomain : I.formula.test.domain = interpolationStrip 1 :=
    I.formula.domain.trans (congrArg interpolationStrip I.strip_width)
  have domain : (D).domain = interpolationStrip 1 := by
    ext z
    constructor
    · exact fun hz => formulaDomain ▸ hz.2.1
    · exact fun hz => ⟨I.entire.symm ▸ mem_univ z, formulaDomain.symm ▸ hz, I.chart (I.maps hz)⟩
  refine ⟨domain, fun j z hz => ?_, fun j u hu => ?_⟩
  · have hz' : z ∈ (D).domain := domain.symm ▸ hz
    exact chartLogIterate_analyticAt E t.path I.formula.test.holomorphic m j hz'
  · have ray : (u : ℂ) ∈ (D).domain := by
      rw [domain]
      change |(u : ℂ).im| < 1
      simp
    revert j
    apply node_induction
    intro j later
    by_cases free : j ∈ range F.freeNode
    · obtain ⟨l, rfl⟩ := free
      rw [(D).free_identity _ ray]
      exact Complex.ext (t.path.free_agreement l u hu).symm (by simpa using t.path.freeLog_real u hu l)
    · rw [(D).dependency_identity _ ray j free, t.path.dependent_agreement j u hu free,
        Complex.ofReal_add, Complex.ofReal_sum]
      change _ + E.background (I.formula.test.value u) j = _
      rw [← I.reference u hu j]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      by_cases hjl : j < l
      · rw [later l hjl, Complex.ofReal_mul, Complex.ofReal_exp]
      · simp [F.triangular j l (le_of_not_gt hjl)]

/-- On the real ray the first vertical derivative is multiplication by the imaginary unit times the real
logarithmic rate. Source: `02-flags.tex:352–364,389–398`. -/
theorem interpolatedPath_vertical_derivative_zero (j : Fin m) (u : ℝ) (hu : t.path.start < u) :
    deriv (fun v : ℝ => (D).logarithm j ((u : ℂ) + Complex.I * v)) 0 =
      Complex.I * (t.path.rate j u : ℂ) := by
  obtain ⟨_, analytic, axis⟩ := interpolatedPath_logarithm_axis E I
  have openStrip : IsOpen (interpolationStrip 1) :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have onStrip : DifferentiableOn ℂ ((D).logarithm j) (interpolationStrip 1) :=
    fun z hz => ((analytic j) z hz).differentiableAt.differentiableWithinAt
  have origin : (u : ℂ) + Complex.I * ((0 : ℝ) : ℂ) ∈ interpolationStrip 1 := by
    change |((u : ℂ) + Complex.I * ((0 : ℝ) : ℂ)).im| < 1
    simp
  have vertical := iteratedDeriv_vertical openStrip onStrip u origin 1
  have horizontal := iteratedDeriv_horizontal openStrip onStrip 0 origin 1
  have near : (fun v : ℝ => (D).logarithm j (v : ℂ)) =ᶠ[𝓝 u]
      fun v => (t.path.referenceLog j v : ℂ) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hu) fun v hv => axis j v hv
  have hJet := realJet_ofReal (f := t.path.referenceLog j)
    (fun r => (t.path.referenceLog_smooth j).of_le (by exact_mod_cast le_top)) 1 u
  rw [realJet_eq_iteratedDeriv, iteratedDeriv_one, iteratedDeriv_one] at hJet
  simp only [iteratedDeriv_one, Complex.ofReal_zero, mul_zero, add_zero, pow_one] at vertical horizontal
  rw [vertical, ← horizontal, near.deriv_eq, hJet]
  rfl

#print axioms interpolatedPath_logarithm_axis
#print axioms interpolatedPath_vertical_derivative_zero

end Hilbert16.FramePolynomial.ChartRoomAssembly
