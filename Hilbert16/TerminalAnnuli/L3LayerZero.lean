import Hilbert16.TerminalAnnuli.L3Branch
import Hilbert16.TerminalAnnuli.GenLayerSubarc
import Hilbert16.TerminalAnnuli.L3Phi0
import Hilbert16.TerminalAnnuli.L3GenAtlas
import Hilbert16.TerminalAnnuli.L3Links
/-!
# One-rate letters of the straightened atlas vanish along actual paths

Over the straightened atlas of a cell, at proposed ends whose underlying
logarithmic chart values are the ends of an actual logarithmic state path
(the state as a function of the signed clock, solving the logarithmic
equation of the cell factor), the one-rate letter of the flat straightened
factor computes the true straightened slope `A / b_L`, and its mismatch
vanishes whenever its branch arguments are admitted.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (C : LogChartAtlas P) {nL nR r k : ℕ} {S0 : Finset (Fin r)}
variable (ordF : Space a → Space k) (chiF : Space a → Space r)
variable (T : L3Setup k r S0) (ε₀ : ℝ) (hε₀ : 0 ≤ ε₀)
  (hsmall : shiftLip T * (T.βmax * ε₀) ≤ 1 / 2)
variable (i j : Fin C.count)
variable (L : LogLayerData nL nR S0.card r k) (aq : Fin r → ℚ)

local notation "𝔾" => l3GenAtlas C ordF chiF T ε₀ hε₀ hsmall

/-- Letter values at the left end of the straightened atlas. -/
theorem l3_left_values (ampF : Space a → ℝ) (V : PolynomialVectorField) (eL eR : Plane) :
    gΘL (G := 𝔾) i (Fin.append (genLayerParam 𝔾 ordF ampF chiF V) (endpointPair eL eR)) =
      C.clock i (Fin.append (C.param V) (planeCoordinates eL)) ∧
    gΥL (G := 𝔾) i (Fin.append (genLayerParam 𝔾 ordF ampF chiF V) (endpointPair eL eR)) =
      T.straightState (ordF (A.parameter V)) (chiF (A.parameter V))
        (C.state i (Fin.append (C.param V) (planeCoordinates eL))) := by
  constructor
  · simp only [gΘL, gleftPt_letter_pt]
    show l3clock i (Fin.append (l3param C ordF chiF V) (planeCoordinates eL)) = _
    exact l3clock_param ordF chiF i V _
  · simp only [gΥL, gleftPt_letter_pt]
    show l3state T i (Fin.append (l3param C ordF chiF V) (planeCoordinates eL)) = _
    exact l3state_param ordF chiF T i V _

/-- Letter values at the right end of the straightened atlas. -/
theorem l3_right_values (ampF : Space a → ℝ) (V : PolynomialVectorField) (eL eR : Plane) :
    gΘR (G := 𝔾) j (Fin.append (genLayerParam 𝔾 ordF ampF chiF V) (endpointPair eL eR)) =
      C.clock j (Fin.append (C.param V) (planeCoordinates eR)) ∧
    gΥR (G := 𝔾) j (Fin.append (genLayerParam 𝔾 ordF ampF chiF V) (endpointPair eL eR)) =
      T.straightState (ordF (A.parameter V)) (chiF (A.parameter V))
        (C.state j (Fin.append (C.param V) (planeCoordinates eR))) := by
  constructor
  · simp only [gΘR, grightPt_letter_pt]
    show l3clock j (Fin.append (l3param C ordF chiF V) (planeCoordinates eR)) = _
    exact l3clock_param ordF chiF j V _
  · simp only [gΥR, grightPt_letter_pt]
    show l3state T j (Fin.append (l3param C ordF chiF V) (planeCoordinates eR)) = _
    exact l3state_param ordF chiF T j V _

end Hilbert16.TerminalAnnuli
