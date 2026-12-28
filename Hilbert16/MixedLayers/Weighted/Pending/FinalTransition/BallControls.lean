import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedCoefficientPoint
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.MixedLayers.ComparableChart
import Hilbert16.MixedLayers.Weighted.Chart
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.Arguments
import Hilbert16.MixedLayers.Weighted.Pending.FinalTransition.ShiftPerturb
import Hilbert16.MixedLayers.Weighted.Pending.Motion
import Hilbert16.OneRateLayers.ChartRestriction
import Hilbert16.OneRateLayers.FlagPresentation
import Hilbert16.OneRateLayers.LayerRawDefs
/-! # Motion balls for final extractions -/

noncomputable section
namespace Hilbert16.MixedLayers.FinalTransitionProof
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : MixedSpec} {a : ℕ} {K : ScalarKernel a} {C : MixedCertificate K S}
  {word : List (Fin a)} {A : PrimitiveFlagMap (.mixed S C) D}

/-- The same motion constant controls ordinary inputs, small arguments, and shifted bases. -/
theorem ball_controls (X : MixedWeightedChart word A) (ν : ℝ) (hν : 0 ≤ ν) :
    ∃ Cmot : ℝ, 1 ≤ Cmot ∧
      ∀ (j : Fin m) (Wscale rho Kf logTerm theta Rej : ℝ) (x0 : ComplexSpace (n + k)),
        let P := X.basePres ν hν
        let mass := ∑ s, ∑ l, |P.exponent s l|
        1 ≤ Wscale → 0 < rho → rho ≤ 1 → 0 ≤ Kf →
        complexOrdinaryPart x0 ∈ X.boxRoom →
        (∀ l, j ≤ l → ‖flagScales X.baseExtension x0 l‖ ≤ Wscale) →
        Kf * Real.exp (-logTerm) ≤ rho / 4 →
        (∀ w ∈ Metric.closedBall (fun i => (b i : ℂ)) (2 * X.radius),
          ∀ s, ‖P.factor s w‖ ≤ Kf) →
        (∀ s, j.val ≤ flagFirstIndex (P.exponent s) → mass * rho + logTerm ≤
          ∑ l, P.exponent s l * (flagScales X.baseExtension x0 l).re) →
        (∀ s, ‖flagShiftFrom X.baseExtension (j.val + 1) (P.exponent s) x0‖ ≤
          Real.exp (theta * Rej)) →
        ∀ y ∈ Metric.ball x0 (rho / (Cmot * Wscale) ^ (m + 1)),
          complexOrdinaryPart y ∈ X.baseData.ordinaryDomain ∧
          ‖complexOrdinaryPart y - complexOrdinaryPart x0‖ ≤ rho ∧
          (∀ s, j.val ≤ flagFirstIndex (P.exponent s) → ‖P.argument s y‖ ≤ rho / 4) ∧
          (∀ s, ‖P.shifted (j.val + 1) s y‖ ≤
            (Kf * Real.exp (mass * rho)) * Real.exp (theta * Rej)) ∧
          ∀ l, j ≤ l → ‖flagScales X.baseExtension y l - flagScales X.baseExtension x0 l‖ ≤ rho := by
  obtain ⟨Cmot, hCmot, hmotion⟩ := X.point_motion
  refine ⟨Cmot, hCmot, ?_⟩
  intro j Wscale rho Kf logTerm theta Rej x0 P mass hWscale hrho hrho1 hKf0 hbox hscales
    hlog hKf hcenter hshift0 y hy
  have hordBall : complexOrdinaryPart x0 ∈ Metric.ball (fun q => (b q : ℂ)) X.radius :=
    (X.boxRoom_sub hbox).2
  have hWarg : ∀ l, j ≤ l → ‖flagScales X.extension x0 l‖ ≤ Wscale := hscales
  have hdist : ‖y - x0‖ < rho / (Cmot * Wscale) ^ (m + 1) := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hy
  obtain ⟨hdom, hball32, _, _, hsc⟩ :=
    hmotion j Wscale rho hWscale hrho hrho1 x0 y hordBall hWarg hdist
  have hmove : ∀ l : Fin m, j.val ≤ l.val →
      ‖flagScales X.baseExtension y l - flagScales X.baseExtension x0 l‖ ≤ rho :=
    fun l hl => hsc l (Fin.le_def.mpr hl)
  have hclosed : complexOrdinaryPart y ∈
      Metric.closedBall (fun q => (b q : ℂ)) (2 * X.radius) := by
    have hlt := Metric.mem_ball.mp hball32
    exact Metric.mem_closedBall.mpr (by linarith [X.radius_pos])
  have hfacY : ∀ s, ‖P.factor s (complexOrdinaryPart y)‖ ≤ Kf := hKf _ hclosed
  have hrad : rho / (Cmot * Wscale) ^ (m + 1) ≤ rho := by
    have hCW : 1 ≤ Cmot * Wscale := one_le_mul_of_one_le_of_one_le hCmot hWscale
    exact div_le_self hrho.le (one_le_pow₀ hCW)
  refine ⟨hdom, (ordinary_sub_le y x0).trans (hdist.le.trans hrad),
    argument_perturb P j.val x0 y Kf rho logTerm hKf0 hrho.le hlog hfacY hmove hcenter, ?_,
    fun l hl => hmove l (Fin.le_def.mp hl)⟩
  intro s
  have hpert := shift_perturb P (j.val + 1) s x0 y mass rho (mass_row P s) hrho.le
    (fun l hl => hmove l (le_trans (Nat.le_succ _) hl))
  calc ‖P.shifted (j.val + 1) s y‖
      = ‖flagShiftFrom X.baseExtension (j.val + 1) (P.exponent s) y‖ *
          ‖P.factor s (complexOrdinaryPart y)‖ := norm_mul _ _
    _ ≤ (‖flagShiftFrom X.baseExtension (j.val + 1) (P.exponent s) x0‖ * Real.exp (mass * rho)) * Kf :=
      mul_le_mul hpert (hfacY s) (norm_nonneg _) (by positivity)
    _ ≤ (Real.exp (theta * Rej) * Real.exp (mass * rho)) * Kf := by
      gcongr
      exact hshift0 s
    _ = (Kf * Real.exp (mass * rho)) * Real.exp (theta * Rej) := by ring

end Hilbert16.MixedLayers.FinalTransitionProof
