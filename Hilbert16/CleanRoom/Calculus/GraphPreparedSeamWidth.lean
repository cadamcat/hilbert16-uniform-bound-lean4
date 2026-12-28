import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Hilbert16.Blueprint.FlagCalculus.SeamCutoffs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.CleanRoom.Calculus.GraphPreparedSeam
/-! # A smooth width inside the prepared graph collar -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Hilbert16.Blueprint

variable {m k : ℕ} {F : FlagSignature m k} {P : FreePath F}

/-- Choose the actual lower quantitative width of the retained collar.
It is positive and smooth throughout the forward room.
Source: `02-flags.tex:581–597`; `03-separation.tex:270–294`. -/
theorem preparedSeamWidth_smooth (G : AngularGeometry P) (sign : Bool) (j : Fin m) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => G.epsilon j / (G.constant * (P.rate j u) ^ 2))
      (Ioi (G.room sign j).start) := by
  have rate : ContDiff ℝ (⊤ : ℕ∞) (P.rate j) := by
    exact contDiff_infty_iff_deriv.mp (P.referenceLog_smooth j) |>.2
  exact contDiffOn_const.div (contDiffOn_const.mul (rate.contDiffOn.pow 2)) fun u hu =>
    (mul_pos G.constant_positive (pow_pos (G.rates_positive sign j u hu) 2)).ne'

/-- The prepared upper seam is smooth on all forward test points and its
derivative vanishes beyond the chosen lower collar width.
Source: `03-separation.tex:270–294`; `04-calculus.tex:115–127,972–1004`. -/
theorem preparedSeam_on_graphRoom (G : AngularGeometry P) (sign : Bool) (j : Fin m) :
    let B := G.room sign j
    let w := fun u => G.epsilon j / (G.constant * (P.rate j u) ^ 2)
    let rule := seamCutoffValue sign (fun u => B.good u + w u / 4) (fun u => w u / 2)
    ContDiffOn ℝ (⊤ : ℕ∞) rule {z : ℂ | B.start < z.re} ∧
      ∀ z, B.start < z.re → fderiv ℝ rule z ≠ 0 → signedHeight sign z - B.good z.re < w z.re := by
  intro B w rule
  have smooth : ContDiffOn ℝ (⊤ : ℕ∞) w (Ioi B.start) := preparedSeamWidth_smooth G sign j
  have positive u (after : B.start < u) : 0 < w u :=
    div_pos (G.epsilon_positive j) (mul_pos G.constant_positive (pow_pos (G.rates_positive sign j u after) 2))
  refine ⟨seamCutoffValue_contDiffOn (B.smooth_good.add (smooth.div_const 4)) (smooth.div_const 2)
    (fun u after => half_pos (positive u after)), ?_⟩
  intro z past active
  have widthCont : ContinuousAt w z.re := smooth.continuousOn.continuousAt (isOpen_Ioi.mem_nhds past)
  exact preparedUpperSeam_fderiv_support sign B.continuous_good.continuousAt widthCont (positive z.re past) active

#print axioms preparedSeamWidth_smooth
#print axioms preparedSeam_on_graphRoom

end Hilbert16.CleanRoom
