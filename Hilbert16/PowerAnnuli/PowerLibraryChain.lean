import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBLibrarySize
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible
import Hilbert16.Blueprint.Elimination.OneRateLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.OneRateLibraries.EveryColumnPrimitiveLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.LayerLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateLibraries.OneRateLayerRetestableLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.OneRateStableRetestableLibrary
import Hilbert16.Blueprint.Elimination.OneRateLibraries.StableLibrarySize
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateLayerNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateLayerRectification
import Hilbert16.Blueprint.Elimination.OneRateNormalization.OneRateStableNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableFormalNormalization
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData2
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Pending.AdditiveBExplicitFamily
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions
/-!
# Library chains from specs

Each retestable library is the end of a linear frozen chain whose links
take only the previous output: residual transformation, slow coefficients,
common primitives, then the library itself (additive-B); rectification,
normalization, then the library (one-rate layer and stable). The only
remaining obligations at letter assembly are therefore the spec formation,
the kernel certificate, size compatibility, expression systems and
output/regularity — composed here once so letters call a single input.
-/

noncomputable section

namespace Hilbert16.PowerAnnuli

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Additive-B library from a spec: the four frozen links composed. -/
theorem additiveB_library_of_spec (S : AdditiveBSpec) :
    ∃ (T : AdditiveBResidualTransformation S)
      (A : AdditiveBSlowCoefficientLibrary T)
      (P : AdditiveBCommonPrimitives A) (B : AdditiveBLibrarySize P),
      ∀ (a : ℕ) (K : ScalarKernel a) (C : AdditiveBCertificate K S),
        B.Compatible C →
          Nonempty (RetestablePrimitiveLibrary (.additiveB S C)) := by
  obtain ⟨κ, -, hκ⟩ := additive_b_library_family_explicit
  obtain ⟨T, A, P, B, -, -, -, hB⟩ := hκ S
  exact ⟨T, A, P, B, hB⟩

/-- One-rate layer library from a spec: rectification, normalization,
then the library. -/
theorem oneRateLayer_library_of_spec (S : LayerSpec) :
    ∃ (R : LayerRectification S) (N : LayerFormalNormalization R)
      (B : LayerLibrarySize N),
      ∀ (a : ℕ) (K : ScalarKernel a) (C : LayerCertificate K S),
        B.Compatible C →
          Nonempty (EveryColumnPrimitiveLibrary (.layer S C)) := by
  obtain ⟨R⟩ := Packages.one_rate_layer_rectification S
  obtain ⟨N⟩ := Packages.one_rate_layer_normalization R
  obtain ⟨B, hB⟩ := Packages.one_rate_layer_retestable_library N
  exact ⟨R, N, B, hB⟩

/-- One-rate stable library from a spec: normalization, then the library. -/
theorem oneRateStable_library_of_spec (S : StableSpec) :
    ∃ (N : StableFormalNormalization S) (B : StableLibrarySize N),
      ∀ (a : ℕ) (K : ScalarKernel a) (C : StableCertificate K S),
        B.Compatible C →
          Nonempty (EveryColumnPrimitiveLibrary (.stable S C)) := by
  obtain ⟨_, _, hN⟩ := Packages.one_rate_stable_normalization
  obtain ⟨N, -⟩ := hN S
  obtain ⟨_, _, hL⟩ := Packages.one_rate_stable_retestable_library
  obtain ⟨B, -, hB⟩ := hL N
  exact ⟨N, B, hB⟩

end Hilbert16.PowerAnnuli

#print axioms Hilbert16.PowerAnnuli.additiveB_library_of_spec
#print axioms Hilbert16.PowerAnnuli.oneRateLayer_library_of_spec
#print axioms Hilbert16.PowerAnnuli.oneRateStable_library_of_spec
