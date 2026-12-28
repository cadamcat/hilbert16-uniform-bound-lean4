import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.AnalyticStep
import Hilbert16.OneRateLayers.Pending.TruncationCutoffReal
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# The truncation cutoffs are real with values in the unit interval

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}
  {C : StableCertificate K S}

/- Proof sketch. The value is the coercion of the real number `stableTruncationWeight … x =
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
theorem stableTruncationCutoff_real (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (word : List (Fin a)) (A : PrimitiveFlagMap (.stable S C) D) (E : FlagChartExtension D)
    (c : ℕ × ℕ) (r) (x : ComplexSpace (n + k))
    (hx : x ∈ (stableTruncationCutoff X C word A E c).domain r) :
    ((stableTruncationCutoff X C word A E c).value r x).im = 0 ∧
      0 ≤ ((stableTruncationCutoff X C word A E c).value r x).re ∧
        ((stableTruncationCutoff X C word A E c).value r x).re ≤ 1 := by
  have hw := analyticStep_pos_lt_one
    (stableProportion X C word c.1 * stableLeadModulus E A x - c.2)
  have hval : ((stableTruncationCutoff X C word A E c).value r x) =
      (stableTruncationWeight X C word A E c.1 c.2 x : ℂ) := rfl
  rw [hval, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, hw.1.le, hw.2.le⟩

end Hilbert16.OneRateLayers
