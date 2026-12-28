import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.OneRateLayerRetestableLibrary
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateLayerNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateLayerRectification
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Terminal.Expressions

/-!
# `one_rate_layer_library_family`

One declaration of `Hilbert16.Blueprint.Elimination.OneRateLibraries`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

end Elimination

namespace Elimination

/-- Compose the actual base-flow reduction and canonical formal construction
with the final primitive descent constructor, without changing the kernel
or imposing physical endpoint ties before independent differentiation.
Source: `07-regular.tex:24–59,68–81,184–303,334–679`. -/
theorem one_rate_layer_library_family (S : LayerSpec) :
    ∃ R : LayerRectification S, ∃ N : LayerFormalNormalization R, ∃ B : LayerLibrarySize N,
      ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S), B.Compatible C →
        Nonempty (EveryColumnPrimitiveLibrary (.layer S C)) := by
  obtain ⟨R⟩ := Packages.one_rate_layer_rectification S
  obtain ⟨N⟩ := Packages.one_rate_layer_normalization R
  obtain ⟨B, h⟩ := Packages.one_rate_layer_retestable_library N
  exact ⟨R, N, B, h⟩
