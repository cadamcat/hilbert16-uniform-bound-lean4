import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
/-! # Decreasing a retained source factor

Source: 03-separation.tex:174–204; 04-calculus.tex:407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Keep the original source index, mechanism, cost and activity proof.
Multiply the factor inequality by the nonnegative original common precision,
source precision and costLower, then compose with the given certificate.
The selected bounds and reserve do not change. -/
theorem TailSourceFactorOutput.mono
    {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ a, PacketEvaluation C (A.test a)}
    {L : ∀ a, TailEvalOn S V (E a)} {B : DifferentiatedPacketBounds A E}
    {TB : TailLabelBoundsOn S V A E B L} {theta theta' : ℝ}
    (h : TailSourceFactorOutput B TB theta) (hnonnegative : 0 ≤ theta')
    (hle : theta' ≤ theta) : TailSourceFactorOutput B TB theta' := by
  refine ⟨hnonnegative, ?_, h.reserve_dominates, ?_⟩
  · exact le_trans (mul_le_mul_of_nonneg_right hle B.sourcePrecision_positive.le) h.common_precision
  · intro i sign j α ha word hw direction q
    obtain ⟨s, hm, hs, hb, hmech, hcost, hprec, hcostLower, hact⟩ :=
      h.sources_retained i sign j α ha word hw direction q
    refine ⟨s, hm, hs, hb, hmech, hcost, ?_, ?_, hact⟩
    · exact le_trans (mul_le_mul_of_nonneg_right hle s.term.precision_positive.le) hprec
    · exact le_trans (mul_le_mul_of_nonneg_right hle s.term.costLower_positive.le) hcostLower

end Hilbert16.IndependentDerivatives
