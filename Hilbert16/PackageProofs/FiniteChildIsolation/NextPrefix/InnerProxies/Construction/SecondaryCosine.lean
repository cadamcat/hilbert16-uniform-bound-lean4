import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
/-!
# Secondary Cosine

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

end

section

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}

variable {Tag : Type} {C : PacketCore Tag F n b} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

/-- Nonnegative thresholds on the existing gap comparisons order all real
reference logarithms in their original index order. -/
theorem referenceLog_antitone_of_enlarged_ready (base : CoupledFarThreshold G)
    {level : ℝ} (hlevel : 0 ≤ level) {i : ι} {u : ℝ}
    (hready : (enlargeCoupledFarThreshold base level).threshold.Ready (A.test i).path u) :
    Antitone (fun l => (A.test i).path.referenceLog l u) := by
  intro r l hrl
  rcases lt_or_eq_of_le hrl with hrl | rfl
  · obtain ⟨e, he, hexpr⟩ := A.gap_comparisons r l hrl
    have hgap := raiseComparisonThreshold_level hready he
    rw [hexpr] at hgap
    dsimp only [RateExpression.eval] at hgap
    linarith
  · exact le_rfl

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
