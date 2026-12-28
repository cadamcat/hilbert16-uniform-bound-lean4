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
import Hilbert16.ChartRoomContinuation.InterpolatedBackgroundJets
import Hilbert16.FlagPaths.DerivBounds
import Hilbert16.FlagPaths.VertCalc
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.SeedBackgrounds
/-! # Vertical derivatives of the interpolated chart background -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Metric Hilbert16.Blueprint Hilbert16.FlagPaths Hilbert16.OneRateLayers
  Hilbert16.OneRateLayers.PathSupply Hilbert16.InversePackets.DatumEstimates

/-- On the half strip the selected background has bounded vertical jets
through any fixed order. The bound is common to all columns and background
coordinates. Source: `02-flags.tex:352–364`, `04-calculus.tex:755–784`. -/
theorem interpolatedPath_background_vertical
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealFlagCoordinates F n b} (E : FlagChartExtension C)
    {R : PacketRequest m n k b} {t : PacketTest F n b R}
    (I : InterpolatedMember E t) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ l (u : ℝ),
      let g := fun v : ℝ => E.background (I.formula.test.value ((u : ℂ) + Complex.I * v)) l
      VSm g (Ioo (-(1 / 2)) (1 / 2)) ∧ VJ N B g (Ioo (-(1 / 2)) (1 / 2)) := by
  classical
  have domain : I.formula.test.domain = interpolationStrip 1 :=
    I.formula.domain.trans (congrArg interpolationStrip I.strip_width)
  have openStrip : IsOpen (interpolationStrip 1) :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have bounded (l : Fin m) : ∃ M : ℝ, ∀ z ∈ I.range, ‖E.background z l‖ ≤ M :=
    I.compact.exists_bound_of_continuousOn ((E.background_analytic l).continuousOn.mono I.chart)
  choose M hM using bounded
  let W := (∑ l, |M l|)
  have Wnonneg : 0 ≤ W := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let B : ℝ := (N.factorial : ℝ) * W * 2 ^ N
  refine ⟨B, by dsimp [B]; positivity, fun l u => ?_⟩
  let f (z : ℂ) := E.background (I.formula.test.value z) l
  let line (v : ℝ) : ℂ := (u : ℂ) + Complex.I * v
  have analytic : AnalyticOnNhd ℂ f (interpolationStrip 1) := fun z hz =>
    (E.background_analytic l _ (I.chart (I.maps hz))).comp
      (I.formula.test.holomorphic z (domain.symm ▸ hz))
  have holo : DifferentiableOn ℂ f (interpolationStrip 1) := fun z hz =>
    (analytic z hz).differentiableAt.differentiableWithinAt
  have mapping {w : ℝ} (hw : w ∈ Ioo (-(1 / 2 : ℝ)) (1 / 2)) :
      |(line w).im| < 1 / 2 := by
    simpa [line] using (abs_lt.mpr hw)
  refine ⟨fun r => ?_, fun w hw r _ hr => ?_⟩
  · have hcont : ContDiffOn ℝ r f (interpolationStrip 1) :=
      (analytic.contDiffOn_of_completeSpace.restrict_scalars ℝ).of_le (by exact_mod_cast le_top)
    have hline : ContDiff ℝ r line :=
      contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
    exact hcont.comp hline.contDiffOn fun w hw => (mapping hw).trans (by norm_num)
  · have hz : line w ∈ interpolationStrip 1 := (mapping hw).trans (by norm_num)
    have ball {z : ℂ} (hz' : z ∈ closedBall (line w) (1 / 2)) :
        z ∈ interpolationStrip 1 := by
      exact (closedBall_half_subset (c₀ := (line w).re) (by linarith) (mapping hw) hz').2.1
    have hcauchy := norm_iteratedDeriv_le_of_closedBall (g := f) (z₀ := line w)
      (r := 1 / 2) (M := W) (by norm_num)
      (fun z hz' => (analytic z (ball hz')).differentiableAt.differentiableWithinAt)
      (fun z hz' => (hM l _ (I.maps (ball hz'))).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ l)))) r
    change ‖iteratedDeriv r (fun v => f (line v)) w‖ ≤ B
    rw [iteratedDeriv_vertical openStrip holo u hz, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    refine hcauchy.trans ?_
    rw [one_div, inv_pow, div_inv_eq_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hr) Wnonneg)
      (pow_le_pow_right₀ (by norm_num) hr) (by positivity) (by positivity)

#print axioms interpolatedPath_background_vertical

end Hilbert16.FramePolynomial.ChartRoomAssembly
