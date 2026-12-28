import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.Stable.ChargeDefs
import Hilbert16.OneRateLayers.Stable.PassageSetup
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# The flag extraction of the stable charge coefficients

An ambient derivative of a stable charge description is again one: a clock
derivative acts on `exp (-k q) q^(-j)` and a bounded derivative on the
coefficient. Along a flag substitution the endpoint damping `ζ = exp (-q)` and the
inverse clock `y = q⁻¹` are formal arrays of strictly positive order; the extracted
array is the formal double series of the derived coefficients, evaluated at the
bounded arguments of the substitution, in these arrays (the triple series of the
layer case with no clock-weighted factor). It depends on the description only
through its coefficients.
Source: `07-regular.tex:433–503`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The complexified bounded part of a direction in stable argument space. -/
def stableBoundedDirection {S : StableSpec} (v : StableArguments S.ordinaryDimension) : StableBoundedPoint S :=
  let (_, z, η) := v
  ((z : ℂ), complexify η)

/-- The charge coefficients of the derivative of a stable charge description in the direction `v`:
`∂_v (exp (-k q) q^(-j) c) = v_q (-k c q^(-j) - j c q^(-j-1)) + exp (-k q) q^(-j) Dc[v]`.
Source: `07-regular.tex:429–431`. -/
def stableChargeDerivative {S : StableSpec} (v : StableArguments S.ordinaryDimension)
    (c : ℕ → ℕ → StableBoundedPoint S → ℂ) : ℕ → ℕ → StableBoundedPoint S → ℂ :=
  fun k j w => (v.1 : ℂ) * (-(k : ℂ) * c k j w +
      (if j = 0 then 0 else -((j - 1 : ℕ) : ℂ) * c k (j - 1) w)) +
    fderiv ℂ (c k j) w (stableBoundedDirection v)

/-- The charge coefficients of the ambient derivative `word`, read through the
certificate's argument layout (outermost letter last applied, as in `independentJet`). -/
def stableJetCoefficient {a : ℕ} {K : ScalarKernel a} {S : StableSpec} (C : StableCertificate K S) :
    List (Fin a) → (ℕ → ℕ → StableBoundedPoint S → ℂ) → ℕ → ℕ → StableBoundedPoint S → ℂ
  | [], c => c
  | j :: rest, c => stableChargeDerivative (C.layout (Pi.single j 1)) (stableJetCoefficient C rest c)

/-- The flag extraction of the stable charge coefficients of the ambient derivative
`word` along one flag substitution: the formal series `∑ c(k, j) ζ^k y^j` in the
arrays `ζ = exp (-q)` and `y = q⁻¹` (the triple series with only clock degree
zero), with both lateral arrays equal.
Source: `07-regular.tex:398–429,433–500`. -/
def stableExtractedArray {S : StableSpec} {N : StableFormalNormalization S}
    {B : StableLibrarySize N} {Φ : StableComplexPassage B}
    (X : StableChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : StableCertificate K S)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.stable S C) D) (word : List (Fin a)) : PairedArray m n b :=
  fun _ =>
    tripleSubstitution
      (fun i l j => if l = 0 then ordinaryGermAt b fun t =>
          stableJetCoefficient C word X.coefficient i j
            (stableBoundedArguments C (A.boundedArguments t)) else 0)
      (formalDecay D (A.clockExpression 0))
      (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0))
      (Ring.inverse (formalClock D (A.clockExpression 0)))

end Hilbert16.OneRateLayers
