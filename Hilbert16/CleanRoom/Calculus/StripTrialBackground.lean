import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Pending.BackgroundImaginarySlope
import Hilbert16.CleanRoom.Calculus.PreparedNativeLineJets
import Hilbert16.CleanRoom.Calculus.TrialPathEstimates
import Hilbert16.OneRateLayers.PathSupply.Pending.CauchyBound
import Hilbert16.OneRateLayers.PathSupply.Pending.RealTaylorJet
/-! # Holomorphic backgrounds on a strip as trial backgrounds

A background which is holomorphic and bounded on a strip has the vertical jets, the real first jet
and the vanishing defect which the path estimates of a trial read on the inner half of the strip.
Source: `02-flags.tex:338–364`; `04-calculus.tex:46–57,705–711,747–786`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.PackageProofs.PathEstimates
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k}

/-- The bound of the first two vertical jets on the inner half of a strip. -/
def stripJetBound (M width : ℝ) : ℝ := M * (4 / width) + 2 * M * (4 / width) ^ 2

theorem stripJetBound_nonneg {M width : ℝ} (hM : 0 ≤ M) (positive : 0 < width) : 0 ≤ stripJetBound M width := by
  unfold stripJetBound; positivity

theorem trialBackground_of_strip {P : FreePath F} {D : BandDetermination P} {M width : ℝ} (hM : 0 ≤ M)
    (positive : 0 < width) (domain : D.domain = interpolationStrip width)
    (analytic : ∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain)
    (bounded : ∀ z ∈ D.domain, ∀ i, ‖D.background z i‖ ≤ M)
    (real : ∀ (t : ℝ) i, D.background t i = (P.referenceBackground t i : ℂ)) (u : ℝ) :
    TrialBackground P D u (stripJetBound M width) (width / 2) := by
  have inside (w : ℝ) (hw : w ∈ Ioo (-(width / 2)) (width / 2)) : (u : ℂ) + Complex.I * (w : ℂ) ∈ D.domain := by
    rw [domain]
    change |((u : ℂ) + Complex.I * (w : ℂ)).im| < width
    have h := abs_lt.mpr hw
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re, Complex.I_im,
      zero_mul, one_mul, zero_add]
    linarith only [h, positive]
  have quarter : 0 < width / 4 := by positivity
  refine ⟨inside, fun i w hw r hr hr2 => ?_, real u, fun i => ?_⟩
  · have ball : closedBall ((u : ℂ) + Complex.I * (w : ℂ)) (width / 4) ⊆ D.domain := by
      intro z hz
      rw [domain]
      change |z.im| < width
      have d := (Complex.abs_im_le_norm (z - ((u : ℂ) + Complex.I * (w : ℂ)))).trans
        (by simpa only [mem_closedBall, dist_eq_norm] using hz)
      have im : (z - ((u : ℂ) + Complex.I * (w : ℂ))).im = z.im - w := by simp
      rw [im] at d
      have h := abs_lt.mpr hw
      have t := abs_sub_abs_le_abs_sub z.im w
      linarith only [d, h, t, positive]
    have vertical := norm_verticalJet_eq_complexJet D.domain_open (analytic i) r (inside w hw)
    rw [realJet, ← iteratedDeriv_eq_iterate] at vertical
    rw [vertical]
    have cauchy := Hilbert16.OneRateLayers.PathSupply.norm_iteratedDeriv_le_of_closedBall quarter
      ((analytic i).mono ball).differentiableOn (fun z hz => bounded z (ball hz) i) r
    refine cauchy.trans ?_
    unfold stripJetBound
    have q0 : 0 < 4 / width := by positivity
    have cases : r = 1 ∨ r = 2 := by omega
    rcases cases with rfl | rfl
    · have e : ((1 : ℕ).factorial : ℝ) * M / (width / 4) ^ 1 = M * (4 / width) := by
        rw [Nat.factorial_one]; field_simp; norm_num
      rw [e]
      have : 0 ≤ 2 * M * (4 / width) ^ 2 := by positivity
      linarith only [this]
    · have e : ((2 : ℕ).factorial : ℝ) * M / (width / 4) ^ 2 = 2 * M * (4 / width) ^ 2 := by
        rw [Nat.factorial_two]; push_cast; field_simp
      rw [e]
      have : 0 ≤ M * (4 / width) := by positivity
      linarith only [this]
  · have here : (u : ℂ) ∈ D.domain := by
      have h := inside 0 ⟨by linarith only [positive], by linarith only [positive]⟩
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using h
    have holo := ((analytic i) u here).differentiableAt.hasDerivAt
    have ray : HasDerivAt (fun t : ℝ => D.background (t : ℂ) i) (deriv (fun z => D.background z i) (u : ℂ)) u :=
      holo.comp_ofReal
    have smooth : DifferentiableAt ℝ (fun t => P.referenceBackground t i) u :=
      ((contDiff_pi.mp P.referenceBackground_smooth i).differentiable (by simp)) u
    have value : deriv (fun z => D.background z i) (u : ℂ) =
        ((deriv (fun t => P.referenceBackground t i) u : ℝ) : ℂ) := by
      have same : (fun t : ℝ => D.background (t : ℂ) i) = fun t : ℝ => (P.referenceBackground t i : ℂ) :=
        funext fun t => real t i
      rw [same] at ray
      exact ray.unique smooth.hasDerivAt.ofReal_comp
    have line : HasDerivAt (fun w : ℝ => (u : ℂ) + Complex.I * (w : ℂ)) Complex.I 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add (u : ℂ)
      simpa using h
    have holo0 : HasDerivAt (fun z => D.background z i) (deriv (fun z => D.background z i) (u : ℂ))
        ((u : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using holo
    have total := holo0.scomp (0 : ℝ) line
    have eq := total.deriv
    simp only [Function.comp_def, smul_eq_mul] at eq
    rw [eq, value]

/-- A holomorphic background has no antiholomorphic defect. -/
theorem strip_defect {P : FreePath F} {D : BandDetermination P} {width : ℝ}
    (domain : D.domain = interpolationStrip width) (positive : 0 < width)
    (analytic : ∀ i, AnalyticOnNhd ℂ (fun z => D.background z i) D.domain) (i : Fin m) :
    ∃ c : ℝ, ∀ z : ℂ, ∀ s : ℝ, s < z.re → |z.im| < width / 2 →
      ‖fderiv ℝ (fun w => D.background w i) z 1 +
        Complex.I * fderiv ℝ (fun w => D.background w i) z Complex.I‖ ≤ c * |z.im| := by
  refine ⟨0, fun z s _ height => ?_⟩
  have hz : z ∈ D.domain := by
    rw [domain]
    change |z.im| < width
    linarith only [height, positive]
  have holo := ((analytic i) z hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  rw [holo.fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, one_smul, smul_eq_mul,
    zero_mul, ← mul_assoc, Complex.I_mul_I]
  simp

#print axioms trialBackground_of_strip
#print axioms strip_defect

end Hilbert16.CleanRoom
