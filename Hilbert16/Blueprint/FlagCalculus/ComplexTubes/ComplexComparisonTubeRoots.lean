import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTrialResidualBound
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeEquation
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeRoot
import Hilbert16.Blueprint.FlagCalculus.ComplexTubes.ComplexTubeTrial
import Hilbert16.ImplicitRoots.ComplexTubeRoots

/-!
# `complex_comparison_tube_roots`

One declaration of `Hilbert16.Blueprint.FlagCalculus.ComplexTubes`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

namespace Packages

/-- Contract x ↦ x-J₀⁻¹K(y,x) on each actual narrow Taylor ball. The
full-tube derivative estimate identifies any two roots along their segment.
Local real implicit functions therefore agree with the chosen roots and
give smooth independent sheets; the first-band sheets are holomorphic.
The tube is fixed before N, so increasing working accuracy preserves the
same branch wherever the old tube and equation agree.
Source: 04-calculus.tex:889–939,943–953. -/
theorem complex_comparison_tube_roots {p q N : ℕ} (P : ComplexTubeEquation p q)
    (T : ComplexTubeTrial P N) (H : ComplexTrialResidualBound T) :
    Nonempty (ComplexTubeRoot T) := by apply @_root_.Hilbert16.Blueprint.Packages.complex_comparison_tube_roots_proof <;> assumption
