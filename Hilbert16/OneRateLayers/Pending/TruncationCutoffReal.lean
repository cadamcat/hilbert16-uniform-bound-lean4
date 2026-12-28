import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.LayerPresentation
import Hilbert16.OneRateLayers.LayerPresentationDefs
import Hilbert16.OneRateLayers.PassageSetup
/-!
# The truncation cutoffs are real with values in the unit interval
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : LayerSpec} {R : LayerRectification S} {N : LayerFormalNormalization R}
  {B : LayerLibrarySize N} {Φ : LayerComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : LayerCertificate K S}

/- Proof sketch. The value is the coercion of the real number `layerTruncationWeight … x =
analyticStep (…)`: imaginary part `0` (`Complex.ofReal_im`), real part the weight (`Complex.ofReal_re`),
in `(0, 1)` by `analyticStep_mem_Ioo`. -/
/-- The step profile lies strictly between zero and one, as in
`analyticStep_mem_Ioo`; stated locally so this file's proof uses no other
unfinished lemma. -/
private theorem analyticStep_pos_lt_one (v : ℝ) : 0 < analyticStep v ∧ analyticStep v < 1 := by
  have he : 0 < Real.exp (-2 * Real.sinh v) := Real.exp_pos _
  have h1 : 0 < 1 + Real.exp (-2 * Real.sinh v) := by linarith
  have h2 : 1 < 1 + Real.exp (-2 * Real.sinh v) := by linarith
  unfold analyticStep
  exact ⟨one_div_pos.mpr h1, (div_lt_one h1).mpr h2⟩

/-- The truncation cutoffs are real with values in `[0, 1]`. Source: `07-regular.tex:511–526`. -/
theorem layerTruncationCutoff_real (X : LayerChargeDescription Φ) (C : LayerCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.layer S C) D) (E : FlagChartExtension D)
    (c : ℕ × ℕ) (r) (x : ComplexSpace (n + k))
    (hx : x ∈ (layerTruncationCutoff X C word A E c).domain r) :
    ((layerTruncationCutoff X C word A E c).value r x).im = 0 ∧
      0 ≤ ((layerTruncationCutoff X C word A E c).value r x).re ∧
        ((layerTruncationCutoff X C word A E c).value r x).re ≤ 1 := by
  have hw := analyticStep_pos_lt_one
    (layerProportion X C word c.1 * layerLeadModulus E A x - c.2)
  have hval : ((layerTruncationCutoff X C word A E c).value r x) =
      (layerTruncationWeight X C word A E c.1 c.2 x : ℂ) := rfl
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hw.1.le, hw.2.le⟩

end Hilbert16.OneRateLayers
