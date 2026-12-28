import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFastTimeFlow
import Hilbert16.TerminalModels.RealFactorCharts
import Hilbert16.TerminalModels.StableRealField
/-! # Ordinary analytic stable fields on compact independent boxes -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

abbrev StableFinitePoint (S : StableSpec) := (ℝ × Space S.ordinaryDimension) × ℝ × ℝ

def stableFiniteArgument (S : StableSpec) (w : StableFinitePoint S) :
    Space (2 + S.ordinaryDimension) := stableSlowArgument w.1.2 w.2.1 w.2.2

def stableFiniteDomain (S : StableSpec) : Set (StableFinitePoint S) :=
  {w | complexify (stableFiniteArgument S w) ∈ S.field.domain}

def stableFiniteField (S : StableSpec) (w : StableFinitePoint S) : ℝ :=
  -w.1.1 * w.2.2 + S.field.realValue (stableFiniteArgument S w)

theorem stableFiniteArgument_analytic (S : StableSpec) (w : StableFinitePoint S) :
    AnalyticAt ℝ (stableFiniteArgument S) w := by
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · fin_cases j
    · exact analyticAt_fst.comp analyticAt_snd
    · exact analyticAt_snd.comp analyticAt_snd
  · simp only [stableFiniteArgument, stableSlowArgument, Fin.append_right]
    change AnalyticAt ℝ (fun u : StableFinitePoint S => u.1.2 j) w
    exact ((ContinuousLinearMap.proj j : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)

theorem stableFiniteDomain_open (S : StableSpec) : IsOpen (stableFiniteDomain S) :=
  S.field.domain_open.preimage ((complexifyLinear (2 + S.ordinaryDimension)).continuous.comp
    (continuous_iff_continuousAt.mpr fun w => (stableFiniteArgument_analytic S w).continuousAt))

theorem stableFiniteField_analytic (S : StableSpec) :
    AnalyticOnNhd ℝ (stableFiniteField S) (stableFiniteDomain S) := by
  intro w hw
  exact ((analyticAt_fst.comp analyticAt_fst).neg.mul
    (analyticAt_snd.comp analyticAt_snd)).add
    ((bounded_field_real_analytic S.field _ hw).comp (stableFiniteArgument_analytic S w))

def stableFiniteBox (S : StableSpec) (M σ R : ℝ) : Set (StableFinitePoint S) :=
  (closedBall 0 M ×ˢ closedBall S.parameterCenter σ) ×ˢ
    Icc (0 : ℝ) 1 ×ˢ Icc (-R) R

theorem stableFiniteBox_subset (S : StableSpec) (M σ R : ℝ)
    (hσ : σ < S.parameterRadius) (hR : R < S.stateRadius) :
    stableFiniteBox S M σ R ⊆ stableFiniteDomain S := by
  intro w hw
  apply stableSlowArgument_room S w.1.2
  · exact (show ‖w.1.2 - S.parameterCenter‖ ≤ σ by
      simpa only [mem_closedBall, dist_eq_norm] using hw.1.2).trans_lt hσ
  · exact hw.2.1
  · exact (abs_le.mpr hw.2.2).trans_lt hR

/-- The independent bounded-clock family is Lipschitz on every fixed
closed smaller box, including its parameter and state boundaries.
Source: 10-terminal.tex:973–1029. -/
theorem stableFiniteField_lipschitz (S : StableSpec) (M σ R : ℝ)
    (hσ : σ < S.parameterRadius) (hR : R < S.stateRadius) :
    ∃ L, LipschitzOnWith L (stableFiniteField S) (stableFiniteBox S M σ R) := by
  have hc : ContDiffOn ℝ 1 (stableFiniteField S) (stableFiniteBox S M σ R) :=
    fun w hw => (stableFiniteField_analytic S w
      (stableFiniteBox_subset S M σ R hσ hR hw)).contDiffAt.contDiffWithinAt
  exact hc.exists_lipschitzOnWith (by norm_num)
    (((convex_closedBall (0 : ℝ) M).prod (convex_closedBall S.parameterCenter σ)).prod
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-R) R)))
    (((isCompact_closedBall (0 : ℝ) M).prod (isCompact_closedBall S.parameterCenter σ)).prod
      (isCompact_Icc.prod isCompact_Icc))

theorem stableFiniteField_bound (S : StableSpec) (M σ R : ℝ) (hR₀ : 0 ≤ R)
    (hσ : σ < S.parameterRadius) (hR : R < S.stateRadius)
    (w : StableFinitePoint S) (hw : w ∈ stableFiniteBox S M σ R) :
    |stableFiniteField S w| ≤ M * R + S.field.bound := by
  have hq : |w.1.1| ≤ M := by
    simpa only [mem_closedBall, Real.dist_eq, sub_zero] using hw.1.1
  have hv : |w.2.2| ≤ R := abs_le.mpr hw.2.2
  have hf : |S.field.realValue (stableFiniteArgument S w)| ≤ S.field.bound :=
    (Complex.abs_re_le_norm _).trans (S.field.bounded _
      (stableFiniteBox_subset S M σ R hσ hR hw))
  calc
    |stableFiniteField S w| ≤ |-w.1.1 * w.2.2| +
        |S.field.realValue (stableFiniteArgument S w)| := abs_add_le _ _
    _ ≤ M * R + S.field.bound := by
      rw [abs_mul, abs_neg]
      exact add_le_add (mul_le_mul hq hv (abs_nonneg _) (abs_nonneg _ |>.trans hq)) hf

end Hilbert16.RawPackets
