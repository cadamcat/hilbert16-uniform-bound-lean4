import Hilbert16.Blueprint.Elimination.MixedConvolution.MixedClusterCalculus
import Hilbert16.Blueprint.Elimination.MixedLibraries.Compatible2
import Hilbert16.Blueprint.Elimination.MixedLibraries.MixedTreeLibrarySize
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedTreeCoefficients
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MixedLayers.Libraries

/-!
# `mixed_undamped_retestable_library`

One declaration of `Hilbert16.Blueprint.Elimination.MixedLibraries`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

end Elimination

namespace Packages

open Elimination

/-- Construct the undamped mixed primitive library from the actual original
tree weights and exact convolution identities. At a positive limiting
slope retain analytic whole-cluster functions for bounded detuning and
the exact separated residue expressions for unbounded detuning. At zero
slope retain the meromorphic residue products, retire the charge cutoff
in the prescribed order, then use their canonical Gevrey coefficients.
The safe-column, source and independent-derivative estimates hold with
controlled-family uniformity. Every actual retest descends through finite
Taylor extraction of the already extracted source arrays.
Source: `08-mixed.tex:209–770,1138–1423,1491–1570`. -/
theorem mixed_undamped_retestable_library {S : MixedSpec} (h : S.damped = false)
    (G : MixedTreeCoefficients S) (Q : MixedClusterCalculus) :
    ∃ B : MixedTreeLibrarySize G, ∀ (a : ℕ) (K : ScalarKernel a) (C : MixedCertificate K S),
      B.Compatible C → Nonempty (RetestablePrimitiveLibrary (.mixed S C)) := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.mixed_undamped_retestable_library_proof <;> assumption
