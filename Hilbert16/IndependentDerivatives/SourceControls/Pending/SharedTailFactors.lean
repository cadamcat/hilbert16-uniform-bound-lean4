import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.SharedTailBounds
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Tails
/-! # Shared threshold conversion preserves the same source certificate -/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Unfold the literal shared constructor. Use each input source index with
unchanged mechanism, cost, precision and costLower; shared readiness implies
label readiness by membership in the left threshold list. The remaining
scalar and truncation equalities are literal projections of that same record.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–127,356–402,407–452. -/
theorem sharedTailBoundsOf_factor_output {S : PacketRequest m n k b}
    {V : PacketAtlas Tag F n b} {C : PacketCore Tag F n b} {W : PacketRequest m n k b}
    {ι : Type} {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
    (TB : OwningSymbols.TailBoundsOn S V A E B L) {theta : ℝ}
    (hTB : TailSourceFactorOutput B TB.toTailLabelBoundsOn theta) :
    SharedTailSourceFactorOutput B (sharedTailBoundsOf TB) theta ∧
      (sharedTailBoundsOf TB).sourcePrecision = TB.sourcePrecision ∧
      (sharedTailBoundsOf TB).lossFactor = TB.lossFactor ∧
      (sharedTailBoundsOf TB).lossOffset = TB.lossOffset ∧
      ∀ t ht, ((sharedTailBoundsOf TB).transition t ht).truncation =
        (TB.transition t ht).truncation := by
  have subset (i : ι) sign j α ha word hw direction q :
      ((sharedTailBoundsOf TB).sources i sign j α ha word hw direction).active q ⊆
        (TB.sources i sign j α ha word hw direction).active q := by
    intro z hz
    exact ⟨⟨⟨hz.1.1.1, hz.1.1.2.1, fun e he => hz.1.1.2.2 e
      (List.mem_append_left _ he)⟩, hz.1.2⟩, hz.2⟩
  have hnum : SymbolPointwiseBounds B (sharedTailBoundsOf TB) := {
    safe_columns := fun i u hs => (TB.safe_columns i u hs).mono
      (fun _ hw e he => hw e (List.mem_append_left _ he)) (le_max_left _ _)
    losses := TB.losses
    join_losses := TB.join_losses }
  refine ⟨⟨hnum, hTB.factor_nonnegative, hTB.common_precision, ?_, ?_⟩, rfl, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨r, hr, hlt, join⟩ := hTB.reserve_dominates
    refine ⟨r, hr, hlt, ?_⟩
    intro i sign j α ha word hw direction q p hp
    obtain ⟨s, hj, hi, hs, hb, active, pay⟩ := join i sign j α ha word hw direction q p hp
    exact ⟨s, hj, hi, hs, hb, (subset i sign j α ha word hw direction q).trans active, pay⟩
  · intro i sign j α ha word hw direction q
    obtain ⟨s, hi, hs, hb, mech, cost, prec, lower, active⟩ :=
      hTB.sources_retained i sign j α ha word hw direction q
    exact ⟨s, hi, hs, hb, mech, cost, prec, lower,
      (subset i sign j α ha word hw direction q).trans active⟩

end Hilbert16.IndependentDerivatives
