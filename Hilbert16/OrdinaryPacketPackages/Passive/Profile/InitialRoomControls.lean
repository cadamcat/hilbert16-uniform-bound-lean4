import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.InitialStripData
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-! # Scalar strip and derivative controls on chosen rooms -/

namespace Hilbert16.Blueprint

/-- Scalar strip membership and a common derivative bound on the chosen rooms. -/
def ScalarInitialRoomControls {ι : Type} {N m : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    (region : ι → Bool → Fin m → Set ℂ) (commonStart : ι → ℝ) : Prop :=
  Hilbert16.OrdinaryPacketPackages.PassiveInitialScalarStripData scalar region commonStart ∧
  ∃ D : ℝ, ∀ i sign j z, z ∈ region i sign j → ‖deriv (scalar i).value z‖ ≤ D

/-- Scalar strip membership on the chosen rooms, and a common derivative bound at the room points
of each member's forward range, from a given start on. -/
def ScalarForwardRoomControls {ι : Type} {N m : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    (region : ι → Bool → Fin m → Set ℂ) (commonStart forward : ι → ℝ) : Prop :=
  Hilbert16.OrdinaryPacketPackages.PassiveInitialScalarStripData scalar region commonStart ∧
  ∃ D : ℝ, ∀ i sign j z, z ∈ region i sign j → forward i ≤ z.re → ‖deriv (scalar i).value z‖ ≤ D

/-- A derivative bound on the entire rooms gives it on every forward range. -/
theorem ScalarInitialRoomControls.toForward {ι : Type} {N m : ℕ}
    {scalar : ι → OrdinaryTest 1 (0 : Space 1) N} {region : ι → Bool → Fin m → Set ℂ}
    {commonStart : ι → ℝ} (h : ScalarInitialRoomControls scalar region commonStart)
    (forward : ι → ℝ) : ScalarForwardRoomControls scalar region commonStart forward :=
  ⟨h.1, let ⟨D, hD⟩ := h.2; ⟨D, fun i sign j z hz _ => hD i sign j z hz⟩⟩

/-- Forward room controls from given starts hold from any later starts. -/
theorem ScalarForwardRoomControls.mono {ι : Type} {N m : ℕ}
    {scalar : ι → OrdinaryTest 1 (0 : Space 1) N} {region : ι → Bool → Fin m → Set ℂ}
    {commonStart forward forward' : ι → ℝ}
    (h : ScalarForwardRoomControls scalar region commonStart forward)
    (hle : ∀ i, forward i ≤ forward' i) :
    ScalarForwardRoomControls scalar region commonStart forward' :=
  ⟨h.1, let ⟨D, hD⟩ := h.2; ⟨D, fun i sign j z hz hf => hD i sign j z hz ((hle i).trans hf)⟩⟩

end Hilbert16.Blueprint
