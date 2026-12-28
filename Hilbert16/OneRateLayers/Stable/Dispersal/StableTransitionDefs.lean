import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.LayerRawDefs
import Hilbert16.OneRateLayers.LayerRawLabels
import Hilbert16.OneRateLayers.LayerTransitionDefs
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableChartDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePlan
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentation
import Hilbert16.OneRateLayers.Stable.Dispersal.StablePresentationDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawDefs
import Hilbert16.OneRateLayers.Stable.Dispersal.StableRawJet
import Hilbert16.OneRateLayers.Stable.Dispersal.TripleCoefficient
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.FormalArray
/-!
# Values of the stable raw functions and of their transitions

The stable case (no outside clock power, only `ℓ = 0`) of the same construction for layer passages.

Every raw function of a stable jet has one value on all its local
representatives: the actual output up to the leading band, the weighted
first-index extractions after it, the terminal ordinary coefficients and zero at
absent labels. The transition at a prefix is that value minus the children's
values times their extracted exponentials `exp (-a Z_j)`, whose scale `Z_j` is
single-valued.

Source: `07-regular.tex:433–509`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
  {S : StableSpec} {N : StableFormalNormalization S}
  {B : StableLibrarySize N} {Φ : StableComplexPassage B} {a : ℕ} {K : ScalarKernel a}

/-- The value of the raw function of a stable jet at a label, on the restricted
chart: the cases of `stableRaw` and `stablePrefixRaw`. -/
def stableRawFun (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (sign : Bool) (α : PacketLabel m) :
    ComplexSpace (n + k) → ℂ := by
  classical
  exact if α.1 = 0 then fun x => stableComplexJet Φ C word ((stableChartData A).point x)
    else if labelAbsent (stableTree X C A word) sign α then fun _ => 0
    else if h : α.1 = Fin.last m then fun x =>
      (flagCoefficient (((stableTree X C A word).array sign).coeff
        (exponentOfCoordinates m (leafExponent α h)))).value (complexOrdinaryPart x)
    else if α.1.val ≤ (stableLeadNode A).val then
      fun x => stableComplexJet Φ C word ((stableChartData A).point x)
    else stablePrefixValue X C word (stableChartData A) α.1.val (Nat.lt_succ_iff.mp α.1.isLt) α.2

/-- The value of the transition remainder of a stable jet at a transition
request with a finite set of extracted children. -/
def stableTransitionFun (X : StableChargeDescription Φ) (C : StableCertificate K S)
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) (t : TransitionRequest m)
    (terms : Finset ℝ) (x : ComplexSpace (n + k)) : ℂ :=
  stableRawFun X C A word t.sign ⟨t.band.castSucc, t.prefixValues⟩ x -
    ∑ c ∈ terms, Complex.exp (-(c : ℂ) * flagScales (stableChartExtension A) x t.band) *
      stableRawFun X C A word t.sign (PacketLabel.child t.band t.prefixValues c) x

end Hilbert16.OneRateLayers
