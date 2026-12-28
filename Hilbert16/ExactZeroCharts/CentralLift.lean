import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
/-!
# Central lifted skeleton from holomorphic data (T1 width increment, glue)

The width increment's central `LiftedFunction` needs no new combinatorics: a
holomorphic function on an open complex set is a single-representative lifted
function (constant tag, that set as domain, the function as value). Smoothness
over ℝ is the codebase idiom `restrictScalars` + `contDiffOn_of_completeSpace`
(`AffineSourceCoreWitness.lean`), and the overlap is definitional. This feeds
the width central once `holomorphicExtensionStatement` supplies `(U, F)`.
-/

noncomputable section

namespace Hilbert16.ExactZeroCharts

open Hilbert16.Blueprint

/-- A holomorphic function on an open complex set is a lifted function with
one representative per tag (constant domain, value and tag-identity). The
per-tag representatives let `realLift` vary across the real domain while all
values come from the single holomorphic function. -/
def holomorphicLiftedFunction (T : Type) (n : ℕ) (U : Set (ComplexSpace n))
    (F : ComplexSpace n → ℂ)
    (hopen : IsOpen U) (hanalytic : AnalyticOnNhd ℂ F U) :
    LiftedFunction T n where
  Representative := T
  tag := fun t => t
  domain := fun _ => U
  domain_open := fun _ => hopen
  value := fun _ => F
  smooth := fun _ => (hanalytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  overlap := by
    intro r s h x hx
    rfl

#print axioms holomorphicLiftedFunction

end Hilbert16.ExactZeroCharts
