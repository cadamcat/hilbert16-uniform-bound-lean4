import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.FastPreChartData
import Hilbert16.OneRateLayers.LayerRawDefs
/-!
# The clock ordinary parts are nearly real near the real germ
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}

/- Proof sketch. Fix `j`. The germ `fun i => (b i : ℂ)` is `complexify b` and lies in `((fastChartData A).clock j).domain`
(`FlagOrdinaryExtension.ball_domain` at `t = b`, `b ∈ Metric.ball b (fastExtension D).radius` by `radius_positive`), so the
value is analytic, hence continuous, there; by `real_agreement` at `t = b` its value at the germ is real, so its imaginary
part is `0`. Continuity gives `δ_j > 0` with `‖value w - value germ‖ < 1/8` on `Metric.ball germ δ_j`, and
`|Im z| ≤ ‖z - value germ‖` for real `value germ` (`Complex.abs_im_le_norm` of the difference, whose imaginary part is
`Im z`). Take `δ := min δ_0 δ_1`. -/
/-- A holomorphic extension of a real-analytic function is real at real points and continuous, so near a real point
the imaginary part of its value is eventually at most `1/8`. -/
private theorem flagOrdinary_im_small_eventually {E : FlagChartExtension D} {f : Space n → ℝ}
    (G : FlagOrdinaryExtension E f) :
    ∀ᶠ w in nhds (complexify b), |(G.value w).im| ≤ 1 / 8 := by
  have hb : b ∈ Metric.ball b E.radius := Metric.mem_ball_self E.radius_positive
  have hmem : complexify b ∈ G.domain := G.ball_domain b hb
  have hcont := (G.analytic _ hmem).continuousAt
  have him : (G.value (complexify b)).im = 0 := by
    rw [G.real_agreement b hb]
    simp
  filter_upwards [Metric.tendsto_nhds.mp hcont (1 / 8) (by norm_num)] with w hw
  have hsub : (G.value w).im = (G.value w - G.value (complexify b)).im := by
    rw [Complex.sub_im, him, sub_zero]
  rw [hsub]
  refine (Complex.abs_im_le_norm _).trans (le_of_lt ?_)
  rw [← dist_eq_norm]
  exact hw

/-- Near the real germ the imaginary parts of both clock ordinary parts are at most `1/8`: they are real at real points
and continuous. Source: `08-mixed.tex:455–458,1233–1243`. -/
theorem exists_clock_im_small_radius (A : PrimitiveFlagMap (.mixed S C) D) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ Metric.ball (fun i => (b i : ℂ)) δ, ∀ j : Fin 2,
      |(((fastChartData A).clock j).value w).im| ≤ 1 / 8 := by
  have hev : ∀ᶠ w in nhds (fun i => (b i : ℂ)), ∀ j : Fin 2,
      |(((fastChartData A).clock j).value w).im| ≤ 1 / 8 :=
    Filter.eventually_all.2 fun j => flagOrdinary_im_small_eventually ((fastChartData A).clock j)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  exact ⟨δ, hδ, fun w hw => hball (Metric.mem_ball.mp hw)⟩

end Hilbert16.MixedLayers
