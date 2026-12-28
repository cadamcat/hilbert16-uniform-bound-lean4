import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.PrefixTail
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.Tails
/-! # Original source factors after retaining a prefix path

Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,403–489.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The literal prefix augmentation copies every source term and its threshold.
Copy the three scalar certificate fields and apply sources_retained to the
same indices. All displayed metadata equalities are reflexive projections.
Source: 03-separation.tex:62–76,174–204; 04-calculus.tex:141–158,403–489. -/
theorem prefixTailBoundsOf_factor_output {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
    (p : Fin m) (π : Space p.val) (hS : ∀ t ∈ S.transitions, p ≤ t.band)
    (TB : OwningSymbols.TailBoundsOn S V A E B L) {theta : ℝ}
    (hTB : TailSourceFactorOutput B TB.toTailLabelBoundsOn theta) :
    TailSourceFactorOutput B
        (prefixTailBoundsOf p π hS TB).toTailLabelBoundsOn theta ∧
      (prefixTailBoundsOf p π hS TB).sourcePrecision = TB.sourcePrecision ∧
      (prefixTailBoundsOf p π hS TB).sourceCount = TB.sourceCount ∧
      (prefixTailBoundsOf p π hS TB).lossFactor = TB.lossFactor ∧
      (prefixTailBoundsOf p π hS TB).lossOffset = TB.lossOffset := by
  refine ⟨⟨hTB.factor_nonnegative, hTB.common_precision, hTB.reserve_dominates, ?_⟩,
    rfl, rfl, rfl, rfl⟩
  intro i sign j α ha word hw direction q
  exact hTB.sources_retained i sign j α ha word hw direction q

end Hilbert16.IndependentDerivatives
