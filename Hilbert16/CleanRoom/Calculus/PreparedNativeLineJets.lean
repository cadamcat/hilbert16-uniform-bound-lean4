import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.PreparedAngularDiskJets
import Hilbert16.CleanRoom.Calculus.PreparedDeterminationJets
import Hilbert16.CleanRoom.Calculus.VerticalFreeJets
/-! # The real and vertical jet reads of native analytic paths -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- The real jet of a signed reference gap uses the actual
holomorphic difference at the real column.
Source: `02-flags.tex:352–365,389–407,495–505`. -/
theorem BandDetermination.referenceGapJet_eq_iteratedDeriv (D : BandDetermination P)
    (analytic : ∀ l, AnalyticOnNhd ℂ (D.logarithm l) D.domain)
    {u : ℝ} (started : P.start < u) (hit : (u : ℂ) ∈ D.domain)
    (realBackground : ∀ᶠ t : ℝ in 𝓝 u, ∀ i, D.background t i = (P.referenceBackground t i : ℂ))
    (i j : Fin m) (r : ℕ) :
    realJet r (fun t => ((P.referenceLog i t - P.referenceLog j t : ℝ) : ℂ)) u =
      iteratedDeriv r (fun w => D.logarithm i w - D.logarithm j w) (u : ℂ) := by
  let G := fun w => D.logarithm i w - D.logarithm j w
  have within : ∀ᶠ t : ℝ in 𝓝 u, (t : ℂ) ∈ D.domain :=
    Complex.continuous_ofReal.continuousAt.eventually (D.domain_open.mem_nhds hit)
  have germ : (fun t : ℝ => ((P.referenceLog i t - P.referenceLog j t : ℝ) : ℂ)) =ᶠ[𝓝 u]
      (fun t : ℝ => G t) := by
    filter_upwards [Ioi_mem_nhds started, within, realBackground] with t past ht same
    dsimp only [G]
    rw [BandDetermination.logarithm_ofReal D past ht same i,
      BandDetermination.logarithm_ofReal D past ht same j, Complex.ofReal_sub]
  have equal : realJet r (fun t : ℝ => ((P.referenceLog i t - P.referenceLog j t : ℝ) : ℂ)) u =
      realJet r (fun t : ℝ => G t) u := by
    simpa only [realJet, ← iteratedDeriv_eq_iterate] using germ.iteratedDeriv_eq r
  have anal : AnalyticOnNhd ℂ G D.domain := fun w hw => (analytic i w hw).sub (analytic j w hw)
  have line := holomorphicLine_realJet D.domain_open anal u 1 0 r
    (by simpa only [mul_one, zero_add] using hit)
  exact equal.trans (by simpa only [mul_one, zero_add, one_pow, one_mul] using line)

/-- The vertical jet of a native holomorphic function has the norm of
its complex jet at the same angular point.
Source: `02-flags.tex:389–407,508–552`. -/
theorem norm_verticalJet_eq_complexJet {g : ℂ → ℂ} {U : Set ℂ} (openU : IsOpen U)
    (analytic : AnalyticOnNhd ℂ g U) {u v : ℝ} (r : ℕ)
    (hit : (u : ℂ) + Complex.I * (v : ℂ) ∈ U) :
    ‖realJet r (fun s : ℝ => g ((u : ℂ) + Complex.I * (s : ℂ))) v‖ =
      ‖iteratedDeriv r g ((u : ℂ) + Complex.I * (v : ℂ))‖ := by
  have line := holomorphicLine_realJet openU analytic v Complex.I (u : ℂ) r
    (by simpa only [mul_comm (v : ℂ) Complex.I] using hit)
  have canonical : (fun s : ℝ => g ((u : ℂ) + (s : ℂ) * Complex.I)) =
      (fun s : ℝ => g ((u : ℂ) + Complex.I * (s : ℂ))) := by
    funext s
    rw [mul_comm (s : ℂ) Complex.I]
  rw [canonical, mul_comm (v : ℂ) Complex.I] at line
  rw [line, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]

/-- At the same native angular point the horizontal phase derivative
is bounded by the first complex derivative.
Source: `02-flags.tex:389–407,508–552`. -/
theorem norm_horizontalPhase_le_complexDeriv {g : ℂ → ℂ} {z : ℂ} (analytic : AnalyticAt ℂ g z) :
    |fderiv ℝ (fun w => (g w).im) z 1| ≤ ‖deriv g z‖ := by
  have realDerivative := analytic.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have scalarDerivative := Complex.imCLM.hasFDerivAt.comp z realDerivative
  have same := congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) scalarDerivative.fderiv
  have eq : fderiv ℝ (fun w => (g w).im) z 1 = (deriv g z).im := by
    rw [show (fun w => (g w).im) = ⇑Complex.imCLM ∘ g from rfl]
    simpa using same
  rw [eq]
  exact Complex.abs_im_le_norm _

/-- Fixed powers of the logarithm in a finite derivative bound are
absorbed by a single exponential with a larger fixed coefficient.
Source: `02-flags.tex:389–407,532–552`. -/
theorem polylogJet_le_exp {f K : ℝ} (one : 1 ≤ f) (nonnegative : 0 ≤ K) (power : ℕ) :
    K * f * (1 + Real.log f) ^ power ≤ Real.exp ((K + 1 + (power : ℝ)) * f) := by
  have fPositive := zero_lt_one.trans_le one
  have fExp : f ≤ Real.exp f := by linarith only [Real.add_one_le_exp f]
  have logExp : 1 + Real.log f ≤ Real.exp f := by
    linarith only [Real.add_one_le_exp f, Real.log_le_sub_one_of_pos fPositive]
  have KExp : K ≤ Real.exp (K * f) := by
    have grow := mul_le_mul_of_nonneg_left one nonnegative
    have est : Real.exp K ≤ Real.exp (K * f) := Real.exp_le_exp.mpr (by linarith only [grow])
    linarith only [est, Real.add_one_le_exp K]
  calc
    _ ≤ Real.exp (K * f) * Real.exp f * (Real.exp f) ^ power :=
      mul_le_mul (mul_le_mul KExp fExp fPositive.le (Real.exp_pos _).le)
        (pow_le_pow_left₀ (by linarith only [Real.log_nonneg one]) logExp _)
        (pow_nonneg (by linarith only [Real.log_nonneg one]) _) (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul f power, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring

#print axioms BandDetermination.referenceGapJet_eq_iteratedDeriv
#print axioms norm_verticalJet_eq_complexJet
#print axioms norm_horizontalPhase_le_complexDeriv
#print axioms polylogJet_le_exp

end Hilbert16.CleanRoom
