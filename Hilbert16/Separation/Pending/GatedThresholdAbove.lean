import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.FamilyCoupling
import Hilbert16.Separation.UniformFamilies
/-!
# A gated threshold above two gated thresholds

Two thresholds over the family's own comparison expressions have a common refinement over the
same expressions: readiness for it implies readiness for both.
Source: 03-separation.tex:91–112.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Two gated thresholds have a gated threshold above both.
Source: 03-separation.tex:91–112. -/
theorem exists_gated_threshold_above {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) {H₁ H₂ : RateThreshold m} (h₁ : familyGate A H₁)
    (h₂ : familyGate A H₂) :
    ∃ H : RateThreshold m, familyGate A H ∧ ThresholdAbove A H H₁ ∧ ThresholdAbove A H H₂ := by
  refine ⟨⟨H₁.comparisons ++ H₂.comparisons⟩, ?_, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact h₁ e h
    · exact h₂ e h
  · intro i u hReady e he
    exact hReady e (List.mem_append.mpr (Or.inl he))
  · intro i u hReady e he
    exact hReady e (List.mem_append.mpr (Or.inr he))

end Hilbert16.Separation
