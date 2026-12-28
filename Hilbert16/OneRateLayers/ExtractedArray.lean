import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChargeDefs
import Hilbert16.OneRateLayers.ChargeDescription
import Hilbert16.OneRateLayers.FlagExtraction
import Hilbert16.OneRateLayers.PassageSetup
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
/-!
# The flag extraction of the layer charge coefficients

An ambient derivative of the charge description is again a charge
description: a clock derivative acts on `exp (-k q) q^(l - j)` and a bounded
derivative on the coefficient. Along a flag substitution write the reduced
variables as formal arrays: the layer exponential `ζ = exp (-q)`, the
clock-weighted exponential `Q = q ζ` and the inverse clock `y = q⁻¹`, all of
strictly positive order. The extracted array is the formal triple series of
the derived coefficients, evaluated at the bounded arguments of the
substitution, in these three arrays. It depends on the description only
through its coefficients, and it does not depend on a numerical anchor or
an optimal truncation.

Source: `07-regular.tex:433–503`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The complexified bounded part of a direction in layer argument space. -/
def layerBoundedDirection {S : LayerSpec}
    (v : LayerArguments S.left.count S.right.count S.ordinaryDimension) : LayerBoundedPoint S :=
  let (_, e, d, z, η) := v
  (complexify e, complexify d, (z : ℂ), complexify η)

/-- The charge coefficients of the derivative of a charge description in the direction `v`:
`∂_v (exp (-k q) q^l q^(-j) c) = v_q (-k c q^(l-j) + (l - j) c q^(l-j-1)) + exp (-k q) q^(l-j) Dc[v]`.
Source: `07-regular.tex:429–431`. -/
def layerChargeDerivative {S : LayerSpec}
    (v : LayerArguments S.left.count S.right.count S.ordinaryDimension)
    (c : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ) : ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ :=
  fun k l j w => (v.1 : ℂ) * (-(k : ℂ) * c k l j w +
      (if j = 0 then 0 else ((l : ℂ) - ((j - 1 : ℕ) : ℂ)) * c k l (j - 1) w)) +
    fderiv ℂ (c k l j) w (layerBoundedDirection v)

/-- The charge coefficients of the ambient derivative `word`, read through the
certificate's argument layout (outermost letter last applied, as in `independentJet`). -/
def layerJetCoefficient {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S) :
    List (Fin a) → (ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ) → ℕ → ℕ → ℕ → LayerBoundedPoint S → ℂ
  | [], c => c
  | j :: rest, c => layerChargeDerivative (C.layout (Pi.single j 1)) (layerJetCoefficient C rest c)

/-- The flag extraction of the charge coefficients of the ambient derivative
`word` along one flag substitution: charge shifts `exp (-k q)` kept as affine
flag shifts with their bounded factors, `q ^ l = q₀ ^ l (1 + Θ) ^ l`, the
inverse-clock series in `h₀ = q₀⁻¹` with its unit `(1 + Θ) ^ (-j)`, and the
first-index Taylor extraction of every strict-small argument. Formally this is
the triple series `∑ c(k, l, j) ζ^(k-l) Q^l y^j` in the arrays `ζ = exp (-q)`,
`Q = q ζ`, `y = q⁻¹`, with both lateral arrays equal. It depends on the
description only through its coefficients.
Source: `07-regular.tex:433–500`. -/
def layerExtractedArray {S : LayerSpec} {R : LayerRectification S}
    {N : LayerFormalNormalization R} {B : LayerLibrarySize N} {Φ : LayerComplexPassage B}
    (X : LayerChargeDescription Φ) {a : ℕ} {K : ScalarKernel a} (C : LayerCertificate K S)
    {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {D : RealFlagCoordinates F n b}
    (A : PrimitiveFlagMap (.layer S C) D) (word : List (Fin a)) : PairedArray m n b :=
  fun _ =>
    tripleSubstitution
      (fun i l j => ordinaryGermAt b fun t =>
        layerJetCoefficient C word X.coefficient (i + l) l j
          (layerBoundedArguments C (A.boundedArguments t)))
      (formalDecay D (A.clockExpression 0))
      (formalClock D (A.clockExpression 0) * formalDecay D (A.clockExpression 0))
      (Ring.inverse (formalClock D (A.clockExpression 0)))

end Hilbert16.OneRateLayers
