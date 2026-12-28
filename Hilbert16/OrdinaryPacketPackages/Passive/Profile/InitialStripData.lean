import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
/-! # Scalar strip data for the initial passive lift -/

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {m : ℕ}

/-- Domain laws needed by a full-domain initial lift; no common numerical
width or inequality between scalar start and geometry start is asserted. -/
structure PassiveInitialScalarStripData {ι : Type} {N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    (region : ι → Bool → Fin m → Set ℂ) (commonStart : ι → ℝ) : Prop where
  forward_strip : ∀ i (z : ℂ), commonStart i < z.re →
    |z.im| < (scalar i).halfWidth → z ∈ (scalar i).domain
  room_width : ∀ i sign j z, z ∈ region i sign j →
    |z.im| < (scalar i).halfWidth

end Hilbert16.OrdinaryPacketPackages
