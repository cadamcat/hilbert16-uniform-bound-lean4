import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Refinements over a controlled family’s own comparisons

Concatenating finite comparison lists gives a common refinement while
retaining the original comparison expressions.
Source: 03-separation.tex:91–112,270–294,1118–1150.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A threshold uses only comparison expressions of the family's own threshold.
Source: 03-separation.tex:91–112; 04-calculus.tex:36–52. -/
def familyGate {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H : RateThreshold m) : Prop :=
  ∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1

/-- Readiness for `H` implies readiness for `H₀` on every member of the family.
Source: 03-separation.tex:91–112. -/
def ThresholdAbove {R : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b R ι)
    (H H₀ : RateThreshold m) : Prop :=
  ∀ i u, H.Ready (A.test i).path u → H₀.Ready (A.test i).path u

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

/-- Readiness implications compose on the same controlled family. -/
theorem thresholdAbove_trans {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {H₁ H₂ H₃ : RateThreshold m}
    (h12 : ThresholdAbove A H₁ H₂) (h23 : ThresholdAbove A H₂ H₃) :
    ThresholdAbove A H₁ H₃ := fun i u h => h23 i u (h12 i u h)

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix
