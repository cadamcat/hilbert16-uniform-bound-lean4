import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationInitial
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationCoefficients
import Hilbert16.ImplicitRoots.InterpolationFunctions
import Hilbert16.ImplicitRoots.InterpolationScheme
import Hilbert16.ImplicitRoots.RealJetBridge
/-! # Taylor estimates for a finite initial formula at a prescribed height -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Set Hilbert16.Blueprint Hilbert16.ImplicitRoots

/-- The Taylor remainder bound uses the real jets of the actual finite initial
formula at its anchor. Source: `04-calculus.tex:741–745,775–784`. -/
theorem interpolationInitial_taylor_at_height
    {n : ℕ} {b : Space n} {Q : OrdinaryInterpolationRequest n b}
    (D : OrdinaryInterpolationDatum Q) {c₀ h : ℝ} (hc₀ : 0 < c₀)
    (scale : c₀ ≤ iScale Q) (height : |h| < Q.width)
    (coefficient : ℕ → Space n) (j : Fin n) :
    ‖interpolationInitial D (iScale Q) c₀ coefficient ((D.anchor : ℂ) + Complex.I * h) j -
      realTaylor Q.matchOrder (fun t => interpolationInitial D (iScale Q) c₀ coefficient t j)
        D.anchor h‖ ≤
      (bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
        basisConst Q.width (Q.matchOrder + 1) * iSize Q coefficient 0 0) *
      |h| ^ (Q.matchOrder + 1) / Q.matchOrder.factorial := by
  let c := iScale Q
  let f : ℂ → ℂ := fun z => iFun D c c₀ coefficient 0 0 z j
  have formula : f = fun z => interpolationInitial D c c₀ coefficient z j := by
    funext z
    exact congrFun (iFun_zero D c c₀ coefficient z) j
  have strip (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |((D.anchor : ℂ) + (t : ℂ) * (Complex.I * h)).im| < Q.width := by
    have im : ((D.anchor : ℂ) + (t : ℂ) * (Complex.I * h)).im = t * h := by simp
    rw [im, abs_mul, abs_of_nonneg ht.1]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (abs_nonneg h)]
  have analytic : AnalyticOnNhd ℂ f (poleFree c) :=
    iFun_analyticOnNhd D hc₀.le scale coefficient 0 0 j
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, (D.anchor : ℂ) + (t : ℂ) * (Complex.I * h) ∈ poleFree c :=
    fun t ht => mem_poleFree_of_im (Q := Q) (strip t ht)
  have start : (D.anchor : ℂ) ∈ poleFree c :=
    mem_poleFree_of_im (Q := Q) (by simpa using Q.width_positive)
  have bound := norm_taylor_segment_le (poleFree_open c) analytic hs Q.matchOrder
    (B := bumpConst (Q.matchOrder + 1) * c₀ * ‖D.jet 0 - b‖ +
      basisConst Q.width (Q.matchOrder + 1) * iSize Q coefficient 0 0) (fun t ht => by
      exact norm_iteratedDeriv_iFun_le D hc₀ scale (iScale_le_one Q) Q.width_positive
        (iScale_mul_width' Q) coefficient 0 0 j (by omega) (strip t ht))
  have jets (a : ℕ) : iteratedDeriv a f D.anchor =
      realJet a (fun t => interpolationInitial D c c₀ coefficient t j) D.anchor := by
    rw [← realJet_restrict (poleFree_open c) analytic a start, formula]
  simp_rw [jets] at bound
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] at bound
  simpa only [realTaylor, formula] using bound

#print axioms interpolationInitial_taylor_at_height

end Hilbert16.FramePolynomial.ChartRoomAssembly
