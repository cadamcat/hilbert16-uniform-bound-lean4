import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

/-
Use reflexivity of all non-cap components of PacketRequest.Refines.
At each cap use min_le_right, since the computed cap is the second
argument of min. No field of the room or the finite demands changes.
Source: 04-calculus.tex:34–54,288–310.
-/
theorem restrictCaps_refines_self {m n k : ℕ} {b : Space n}
    (W : PacketRequest m n k b) (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    W.Refines (restrictCaps W ε hε) := by
  refine ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _, fun _ h => h,
    le_rfl, fun _ => min_le_right _ _, fun _ h => h, Finset.Subset.refl _, le_rfl, le_rfl,
    le_rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩

end Hilbert16.PacketCalculus.SourceDemand
