import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.OwningSymbols.Pending.SourceLossCut
/-! # Choosing source-loss cuts with the numerical tail of the original bounds -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}

/-- After one common rate-and-gap tail, the known baseline pays the new
comparison list at every time on each original path.
Source: 03-separation.tex:91–112,174–204; 04-calculus.tex:46–77,407–429. -/
def PaidByNumericalTail (A : ControlledPacketTests F b R ι) (base cut : RateThreshold m) : Prop :=
  ∃ tail, CommonFar A tail ∧ ∀ i u, base.Ready (A.test i).path u →
    tail.Ready (A.test i).path u → cut.Ready (A.test i).path u

/-- A fixed source-loss cut can use the numerical tail when the old bounds
carry one. The baseline comparisons and literal indexed sources are retained.
Source: 03-separation.tex:174–204; 04-calculus.tex:59–77,110–122,407–429. -/
theorem sourceLossCut_with_numerical_tail (B : DifferentiatedPacketBounds A E)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ (K : ℝ) (H : RateThreshold m), 0 ≤ K ∧
      (∀ d ∈ H.comparisons, ∃ t ∈ A.threshold.comparisons, d.1 = t.1) ∧
      (∀ d ∈ B.threshold.comparisons, d ∈ H.comparisons) ∧
      NumericalSourceLossBounds A E B.toUniformPacketBounds B.fixedSourceLossData ε K H ∧
      (NumericalSourceLossesOn E B → PaidByNumericalTail A B.threshold H) := by
  by_cases numerical : NumericalSourceLossesOn E B
  · obtain ⟨K, tail, nonnegative, names, losses⟩ := numerical ε positive
    let H : RateThreshold m := ⟨B.threshold.comparisons ++ tail.comparisons⟩
    refine ⟨K, H, nonnegative, ?_, fun _ hd => List.mem_append_left _ hd, losses, ?_⟩
    · intro d hd
      rcases List.mem_append.mp hd with base | late
      · exact B.threshold_expressions d base
      · exact names.expressions d late
    · intro _
      exact ⟨tail, names, fun _ _ base late => (RateThreshold.ready_append B.threshold tail).mpr ⟨base, late⟩⟩
  · obtain ⟨K, H, nonnegative, names, base, losses⟩ := Hilbert16.OwningSymbols.sourceLossCut_exists B ε positive
    exact ⟨K, H, nonnegative, names, base, losses, fun h => (numerical h).elim⟩

#print axioms sourceLossCut_with_numerical_tail

end Hilbert16.CleanRoom
