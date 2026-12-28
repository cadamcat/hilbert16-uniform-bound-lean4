import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.ExponentialMonomial.ScaleModulus
/-! # Rate and gap comparisons for the scale modulus -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.CleanRoom

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The scale modulus uses only reference logarithms and their ordered gaps.
Source: 04-calculus.tex:46–77,299–307. -/
theorem scaleModulusThreshold_commonFar (A : ControlledPacketTests F b R ι) :
    CommonFar A (scaleModulusThreshold A) := by
  intro e he
  rcases List.mem_append.mp he with logs | gaps
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp logs
    exact Or.inl ⟨j, rfl⟩
  · obtain ⟨j, _, pair⟩ := List.mem_flatMap.mp gaps
    obtain ⟨l, _, pair⟩ := List.mem_filterMap.mp pair
    by_cases ordered : j < l
    · rw [ite_eq_left ordered] at pair
      cases pair
      exact Or.inr (Or.inr (Or.inl ⟨j, l, ordered, rfl⟩))
    · rw [ite_eq_right ordered] at pair
      cases pair

#print axioms scaleModulusThreshold_commonFar

end Hilbert16.ExponentialMonomial
