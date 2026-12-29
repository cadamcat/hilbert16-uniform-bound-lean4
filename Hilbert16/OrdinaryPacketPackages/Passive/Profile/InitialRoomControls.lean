import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-! # Scalar strip and derivative controls on chosen rooms -/

namespace Hilbert16.Blueprint

/-- Scalar strip membership on the chosen rooms, and a common derivative bound at the room points
of each member's forward range, from a given start on. -/
def ScalarForwardRoomControls {ι : Type} {N m : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    (region : ι → Bool → Fin m → Set ℂ) (commonStart forward : ι → ℝ) : Prop :=
  Hilbert16.OrdinaryPacketPackages.PassiveInitialScalarStripData scalar region commonStart ∧
  ∃ D : ℝ, ∀ i sign j z, z ∈ region i sign j → forward i ≤ z.re → ‖deriv (scalar i).value z‖ ≤ D

end Hilbert16.Blueprint
