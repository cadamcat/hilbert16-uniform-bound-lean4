import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FlagPaths.CxValues
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.RealCalc
import Hilbert16.OneRateLayers.PathSupply.ChartContextData
import Hilbert16.OneRateLayers.Pending.FlagLogUnique
/-! # The value and first vertical jet of a chart logarithm on its real ray -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Filter Set Hilbert16.Blueprint Hilbert16.OneRateLayers Hilbert16.OneRateLayers.PathSupply
  Hilbert16.FlagPaths
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {C : RealFlagCoordinates F n b}

/-- The real reference is the triangular solution with the actual chart
backgrounds and the retained free logarithms. Source: `02-flags.tex:338–364`. -/
theorem initialChartDetermination_log_at_real (E : FlagChartExtension C) (P : FreePath F)
    {f : ℂ → ComplexSpace n} {U : Set ℂ} (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ f U)
    (u : ℝ) (past : P.start < u)
    (background : ∀ j, (P.referenceBackground u j : ℂ) = E.background (f u) j) (j : Fin m) :
    (chartDetermination E P f U openU analytic).logarithm j u = (P.referenceLog j u : ℂ) := by
  have eq := flagLogVector_unique F (E.background (f u)) (P.freeLog u)
    (fun j => (P.referenceLog j u : ℂ))
    (fun l => by
      apply Complex.ext
      · exact P.free_agreement l u past
      · simpa only [Complex.ofReal_im] using (P.freeLog_real u past l).symm)
    (fun d dependent => by
      rw [P.dependent_agreement d u past dependent]
      push_cast
      rw [background d])
  exact (congrFun eq j).symm

/-- The selected chart logarithms are holomorphic on their determination
domain. This follows by the triangular dependency equations.
Source: `02-flags.tex:338–364`. -/
theorem initialChartDetermination_log_analytic (E : FlagChartExtension C) (P : FreePath F)
    {f : ℂ → ComplexSpace n} {U : Set ℂ} (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ f U) :
    let D := chartDetermination E P f U openU analytic
    ∀ j, AnalyticOnNhd ℂ (D.logarithm j) D.domain := by
  let D := chartDetermination E P f U openU analytic
  change ∀ j, AnalyticOnNhd ℂ (D.logarithm j) D.domain
  refine node_induction fun j later => ?_
  by_cases free : j ∈ Set.range F.freeNode
  · obtain ⟨l, rfl⟩ := free
    intro z hz
    have freeLog := (analyticAt_pi_iff.mp (P.freeLog_analytic z hz.1)) l
    exact freeLog.congr (Filter.eventuallyEq_of_mem (D.domain_open.mem_nhds hz)
      (fun w hw => (D.free_identity w hw l).symm))
  · intro z hz
    have summand (l : Fin m) : AnalyticAt ℂ (fun w => (F.coefficient j l : ℂ) *
        Complex.exp (D.logarithm l w)) z := by
      by_cases after : j < l
      · exact analyticAt_const.mul (analyticAt_cexp.comp (later l after z hz))
      · simpa only [F.triangular j l (le_of_not_gt after), Complex.ofReal_zero, zero_mul] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
    have sum : AnalyticAt ℂ (∑ l : Fin m, fun w => (F.coefficient j l : ℂ) *
        Complex.exp (D.logarithm l w)) z := Finset.univ.analyticAt_sum fun l _ => summand l
    have sum' : AnalyticAt ℂ (fun w => ∑ l : Fin m, (F.coefficient j l : ℂ) *
        Complex.exp (D.logarithm l w)) z := by
      rw [← show (∑ l : Fin m, fun w => (F.coefficient j l : ℂ) * Complex.exp (D.logarithm l w)) =
        (fun w => ∑ l : Fin m, (F.coefficient j l : ℂ) * Complex.exp (D.logarithm l w)) from
          funext fun w => Fintype.sum_apply w _]
      exact sum
    have bg := ((E.background_analytic j) (f z) hz.2.2).comp (analytic z hz.2.1)
    exact (sum'.add bg).congr (Filter.eventuallyEq_of_mem (D.domain_open.mem_nhds hz)
      (fun w hw => (D.dependency_identity w hw j free).symm))

/-- The first vertical derivative at the real ray is the real rate multiplied
by the imaginary unit. Source: `02-flags.tex:352–387`. -/
theorem initialChartDetermination_vertical_at_real (E : FlagChartExtension C) (P : FreePath F)
    {f : ℂ → ComplexSpace n} {U : Set ℂ} (openU : IsOpen U) (analytic : AnalyticOnNhd ℂ f U)
    (u : ℝ) (past : P.start < u)
    (background : ∀ v, P.start < v → ∀ j, (P.referenceBackground v j : ℂ) = E.background (f v) j) :
    let D := chartDetermination E P f U openU analytic
    (u : ℂ) ∈ D.domain → ∀ j,
      (fun v : ℝ => D.logarithm j ((u : ℂ) + Complex.I * v)) 0 = (P.referenceLog j u : ℂ) ∧
      deriv (fun v : ℝ => D.logarithm j ((u : ℂ) + Complex.I * v)) 0 =
        Complex.I * (P.rate j u : ℂ) := by
  let D := chartDetermination E P f U openU analytic
  change (u : ℂ) ∈ D.domain → ∀ j,
    (fun v : ℝ => D.logarithm j ((u : ℂ) + Complex.I * v)) 0 = (P.referenceLog j u : ℂ) ∧
    deriv (fun v : ℝ => D.logarithm j ((u : ℂ) + Complex.I * v)) 0 =
      Complex.I * (P.rate j u : ℂ)
  intro inside j
  have point : (u : ℂ) + Complex.I * ((0 : ℝ) : ℂ) = u := by simp
  have inside' : (u : ℂ) + Complex.I * ((0 : ℝ) : ℂ) ∈ D.domain := by simpa only [point] using inside
  have zero : D.logarithm j ((u : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) = (P.referenceLog j u : ℂ) := by
    rw [point]
    exact initialChartDetermination_log_at_real E P openU analytic u past (background u past) j
  refine ⟨zero, ?_⟩
  have holo : DifferentiableOn ℂ (D.logarithm j) D.domain := fun z hz =>
    (initialChartDetermination_log_analytic E P openU analytic j z hz).differentiableAt.differentiableWithinAt
  have vertical := iteratedDeriv_vertical D.domain_open holo u inside' 1
  have horizontal := iteratedDeriv_horizontal D.domain_open holo 0 inside' 1
  rw [iteratedDeriv_one, iteratedDeriv_one] at vertical horizontal
  rw [vertical, pow_one, ← horizontal]
  congr 1
  have near : (fun v : ℝ => D.logarithm j ((v : ℂ) + Complex.I * ((0 : ℝ) : ℂ))) =ᶠ[𝓝 u]
      fun v : ℝ => (P.referenceLog j v : ℂ) := by
    filter_upwards [Ioi_mem_nhds past] with v later
    simpa using initialChartDetermination_log_at_real E P openU analytic v later (background v later) j
  rw [near.deriv_eq]
  have smooth : Smooth (P.referenceLog j) :=
    fun r => (P.referenceLog_smooth j).of_le (by exact_mod_cast le_top)
  simpa only [iteratedDeriv_one, FreePath.rate] using iteratedDeriv_ofReal smooth 1 u

#print axioms initialChartDetermination_log_at_real
#print axioms initialChartDetermination_log_analytic
#print axioms initialChartDetermination_vertical_at_real

end Hilbert16.FramePolynomial.ChartRoomAssembly
