import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.OneRateLayers.Stable.ExtractedArray
import Hilbert16.OneRateLayers.Stable.PassageSetup
/-!
# Stable charge coefficients as triple coefficients

A stable charge description has no outside power of the clock: in the triple
indexing `c(k, ℓ, j)` of charge, outside clock degree and inverse-clock degree
of the layer passages, only `ℓ = 0` occurs. The derived coefficients of an
ambient word are placed at `ℓ = 0`, all others vanish.
Source: `07-regular.tex:138–183,398–431`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The charge coefficients of the ambient derivative `word` of a stable charge
description in the triple indexing: charge `k`, outside clock degree `ℓ`
(only `ℓ = 0`) and inverse-clock degree `j`. -/
def stableTripleJetCoefficient {a : ℕ} {K : ScalarKernel a} {S : StableSpec} (C : StableCertificate K S)
    (word : List (Fin a)) (c : ℕ → ℕ → StableBoundedPoint S → ℂ) (k l j : ℕ) (w : StableBoundedPoint S) : ℂ :=
  if l = 0 then stableJetCoefficient C word c k j w else 0

end Hilbert16.OneRateLayers
