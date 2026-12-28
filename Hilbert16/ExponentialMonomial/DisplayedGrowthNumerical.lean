import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.DisplayedFamilyGrowth
import Hilbert16.ExponentialMonomial.ScaleModulus
/-! # Numerical comparisons for displayed label growth -/

set_option autoImplicit false

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {Q : PacketRequest m n k b} {ι : Type}

/-- The scale and modulus thresholds used for displayed raw growth are
finite lists of rate and gap comparisons. -/
theorem displayedGrowthThreshold_commonFar (A : ControlledPacketTests F b Q ι) :
    CommonFar A (displayedGrowthThreshold A) := by
  intro d hd
  rcases List.mem_append.mp hd with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      exact Or.inl ⟨j, rfl⟩
    · obtain ⟨j, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨l, _, h⟩ := List.mem_filterMap.mp h
      split at h
      next order =>
        obtain rfl := Option.some.inj h
        exact Or.inr (Or.inr (Or.inl ⟨j, l, order, rfl⟩))
      next => contradiction
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨j, rfl⟩

#print axioms displayedGrowthThreshold_commonFar

end Hilbert16.CleanRoom
