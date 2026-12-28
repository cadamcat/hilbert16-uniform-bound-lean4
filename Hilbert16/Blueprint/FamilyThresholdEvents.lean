import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Numerical threshold tails of controlled families

A family event retains comparison expressions while its numerical constant
and comparison thresholds increase.
-/

namespace Hilbert16.Blueprint

/-- A property holding above one numerical constant and a finite threshold
whose comparison expressions belong to the controlled family. -/
def EventuallyInFamilyThreshold {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    (P : ℝ → RateThreshold m → Prop) : Prop :=
  ∃ (K₀ : ℝ) (H₀ : RateThreshold m),
    (∀ e ∈ H₀.comparisons, ∃ t ∈ T.threshold.comparisons, e.1 = t.1) ∧
    ∀ K H, K₀ ≤ K → (∀ e ∈ H₀.comparisons, e ∈ H.comparisons) → P K H

end Hilbert16.Blueprint
