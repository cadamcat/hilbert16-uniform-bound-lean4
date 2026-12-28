import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.BoxKernels.PowerNozero.ClockFlow
import Hilbert16.BoxKernels.PowerNozero.LetterBase
import Hilbert16.Challenge
import Hilbert16.PowerAnnuli.ClassCovers
import Hilbert16.PowerAnnuli.Engines
import Hilbert16.PowerAnnuli.Large.LargeActual
import Hilbert16.PowerAnnuli.Large.LargePresentation
import Hilbert16.PowerAnnuli.Large.LargeSubarc
import Hilbert16.PowerAnnuli.LayerLarge.LetterData
import Hilbert16.PowerAnnuli.Short.ShortActual
import Hilbert16.PowerAnnuli.Short.ShortSubarc
import Hilbert16.TerminalAnnuli.AnnulusData
/-!
# Residual layer letters: `lyArgs_actual`
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : AnnulusData P ε}

/- Proof sketch. As `lgArgs_actual` (Large/LargeSubarc.lean): unfold `argsF`, `argsFRaw`,
`lgArgsRaw`, rewrite the readings with `rdB_ann`, `rdC_ann`, `rdO_ann`, `rdClockL_ann`,
`rdStateL_ann` (resp. `rdClockR_ann`, `rdStateR_ann`) and the clock hypotheses `h₁`, `h₂`;
unfold `largeArg`, `profAt`; `congr 1` and `Real.rpow_neg_one`, `div_eq_mul_inv`. -/
/-- At actual endpoints whose trim points have the trim clocks, the trim
arguments of a residual layer letter are the large-weight arguments of the
two trims. -/
theorem LyLetterData.lyArgs_actual (G : LyLetterData N)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (i j : Fin L0.count)
    {V : PolynomialVectorField} (hV : V.DegreeLE d) (eL eR z₁ z₂ : Plane)
    (hL : Fin.append (A.parameter V) (planeCoordinates eL) ∈ P.region)
    (hR : Fin.append (A.parameter V) (planeCoordinates eR) ∈ P.region)
    (hdL : Fin.append (L0.param V) (planeCoordinates eL) ∈ (L0.chart i).graph.base)
    (hdR : Fin.append (L0.param V) (planeCoordinates eR) ∈ (L0.chart j).graph.base)
    (h₁ : clockAt P V z₁ = G.T₁ (N.amplitude (A.parameter V)) (clockAt P V eL))
    (h₂ : clockAt P V z₂ = G.T₂ (N.amplitude (A.parameter V)) (clockAt P V eR)) :
    G.argsF L0 i (Fin.append (annLetterParam L0 N V) (endpointPair eL eR)) =
        largeArg N V eL z₁ ∧
      G.argsB L0 j (Fin.append (annLetterParam L0 N V) (endpointPair eL eR)) =
        largeArg N V eR z₂ := by
  constructor
  · simp only [LyLetterData.argsF, LyLetterData.argsFRaw, lgArgsRaw, rdB_ann, rdC_ann, rdO_ann]
    rw [rdClockL_ann L0 N V hV i eL eR hL hdL, rdStateL_ann L0 N V hV i eL eR hL hdL, ← h₁]
    unfold largeArg profAt
    congr 1
    rw [show ((-1 : ℚ) : ℝ) = -1 by norm_num, Real.rpow_eq_pow, Real.rpow_neg_one,
      div_eq_mul_inv]
  · simp only [LyLetterData.argsB, LyLetterData.argsBRaw, lgArgsRaw, rdB_ann, rdC_ann, rdO_ann]
    rw [rdClockR_ann L0 N V hV j eL eR hR hdR, rdStateR_ann L0 N V hV j eL eR hR hdR, ← h₂]
    unfold largeArg profAt
    congr 1
    rw [show ((-1 : ℚ) : ℝ) = -1 by norm_num, Real.rpow_eq_pow, Real.rpow_neg_one,
      div_eq_mul_inv]

end Hilbert16.PowerAnnuli
