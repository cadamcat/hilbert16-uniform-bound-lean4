import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
/-! # A numerical source-loss cut with the baseline retained -/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- Select one numerical loss cut of the fixed sources before constructing
the output prefactors. Source: 04-calculus.tex:407–429,455–489.

Unpack `B.sourceLossEvent epsilon hEpsilon` into K0,H0 and its retaining tail.
Use K = max 0 K0 and H with comparisons B.threshold ++ H0.
The baseline expressions come from B.threshold_expressions, the other
expressions from the event; apply the retaining tail and its baseline guard. -/
theorem sourceLossCut_exists (B : DifferentiatedPacketBounds A E)
    (epsilon : ℝ) (hEpsilon : 0 < epsilon) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧
      (∀ e ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1) ∧
      (∀ e ∈ B.threshold.comparisons, e ∈ H.comparisons) ∧
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData
        epsilon K H := by
  obtain ⟨K₀, H₀, hFamily, hRetain⟩ := B.sourceLossEvent epsilon hEpsilon
  -- The event's tail keeps the same fixed source data. Raise the constant to
  -- be nonnegative and retain the baseline comparisons in front of the tail.
  let K : ℝ := max 0 K₀
  let H : RateThreshold m := ⟨B.threshold.comparisons ++ H₀.comparisons⟩
  have hK₀ : K₀ ≤ K := le_max_right 0 K₀
  have hTail : ∀ e ∈ H₀.comparisons, e ∈ H.comparisons :=
    fun e he => List.mem_append_right _ he
  have hCut := hRetain K H hK₀ hTail
  refine ⟨K, H, le_max_left 0 K₀, ?_, ?_, hCut.2 ?_⟩
  · intro e he
    rcases List.mem_append.mp he with he | he
    · exact B.threshold_expressions e he
    · exact hFamily e he
  · intro e he
    exact List.mem_append_left _ he
  · intro e he
    exact List.mem_append_left _ he

end Hilbert16.OwningSymbols
