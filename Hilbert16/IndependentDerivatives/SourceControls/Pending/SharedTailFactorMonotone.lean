import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
/-! # Decreasing a source factor in shared tail bounds

Source: 03-separation.tex:174–205; 04-calculus.tex:356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Keep the exact original source index, mechanism, cost and activity.
Multiply the factor inequality by the nonnegative original common precision,
source precision and costLower, then compose with the given inequalities.
The selected shared bounds, threshold and reserve remain the same. -/
theorem SharedTailSourceFactorOutput.mono
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {L : ∀ a, TailEvalOn S V (E a)} {B : DifferentiatedPacketBounds A E}
    {TB : Blueprint.TailBoundsOn S V A E B L} {theta theta' : ℝ}
    (h : SharedTailSourceFactorOutput B TB theta) (hnonnegative : 0 ≤ theta')
    (hle : theta' ≤ theta) : SharedTailSourceFactorOutput B TB theta' := by
  refine ⟨h.pointwise, hnonnegative, ?_, h.reserve_dominates, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hle B.sourcePrecision_positive.le) h.common_precision
  · intro i sign j α ha word hw direction q
    obtain ⟨s, hm, hs, hb, hmech, hcost, hprec, hcostLower, hact⟩ :=
      h.sources_retained i sign j α ha word hw direction q
    refine ⟨s, hm, hs, hb, hmech, hcost, ?_, ?_, hact⟩
    · exact le_trans (mul_le_mul_of_nonneg_right hle s.term.precision_positive.le) hprec
    · exact le_trans (mul_le_mul_of_nonneg_right hle s.term.costLower_positive.le) hcostLower

end Hilbert16.IndependentDerivatives
