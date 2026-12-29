import Hilbert16.ExponentialMonomial.ScaleModulusNumerical
import Hilbert16.PacketCalculus.Pending.PolySourceAlgebra
/-! # Rate and gap comparisons for the displayed weight jets -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.CleanRoom Hilbert16.PacketCalculus.SourceAlgebra

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type}

/-- The weight-jet tail adds one explicit logarithm bound for each band
and requested derivative word. Source: 04-calculus.tex:291–307,343–354. -/
theorem transitionWeightLossThreshold_commonFar (A : ControlledPacketTests F b R ι) (η : ℝ) :
    CommonFar A (transitionWeightLossThreshold A η) := by
  intro e he
  rcases List.mem_append.mp he with scale | weights
  · exact scaleModulusThreshold_commonFar A e scale
  · obtain ⟨word, _, weights⟩ := List.mem_flatMap.mp weights
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp weights
    exact Or.inl ⟨j, rfl⟩

end Hilbert16.ExponentialMonomial
