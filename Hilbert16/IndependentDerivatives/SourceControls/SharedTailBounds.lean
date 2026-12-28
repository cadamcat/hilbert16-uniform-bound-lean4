import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
import Hilbert16.Blueprint.FlagCalculus.TailBoundsData
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagCalculus.UnitSourceBounds
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.OwningSymbols.ColumnPoints
import Hilbert16.OwningSymbols.Pending.SharedTailBounds
import Hilbert16.OwningSymbols.Tails
/-! # A selected shared tail with its original source factors

The shared threshold joins the label and transition thresholds. The constant
is their maximum; source terms, numerical losses and truncations are copied.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–127,356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Numerical implications of the selected symbol's formula and the
simultaneous column inherited from the packet. These estimates refer
to the same determinations and constants as the selected bounds.
Source: 03-separation.tex:149–205 and 04-calculus.tex:356–402,407–429. -/
structure SymbolPointwiseBounds {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)} (B : DifferentiatedPacketBounds A E)
    (TB : Blueprint.TailBoundsOn S V A E B L) : Prop where
  /-- The packet column works for this symbol on its requested interval.
  Source: 03-separation.tex:149–172 and 04-calculus.tex:46–77. -/
  safe_columns : ∀ i u, SafeColumn (E i) B.threshold B.constant u →
    TailColumnBound (L i) TB.threshold TB.constant u
  /-- Tail factors are loss-controlled wherever the packet's factors are: a tail
  function is a local formula in the packet's functions and current scales.
  At this point the hypotheses supply all numerical estimates.
  Source: 04-calculus.tex:407–415,455–489. -/
  losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
    ∀ i sign (j : Fin m) z cost,
    z ∈ ((A.test i).geometry.room sign j).domain →
    NumericalLossFactorsAt B.toUniformPacketBounds B.fixedSourceLossData
      eta c i sign j z cost →
    (∀ sign' (j' l : Fin m), j' ≤ l →
      z ∈ ((A.test i).geometry.room sign' j').domain →
      |(((A.test i).geometry.determination sign' j').scale l z).re| +
        logPlusNorm (((A.test i).geometry.determination sign' j').scale l z) ≤ eta * cost + c) →
    ∀ sign' α, (A.test i).MainLossDemandAt S sign' α z →
    ∀ word ∈ S.derivatives, z ∈ (L i).lossDomain sign' α →
      logPlusNorm (((L i).raw sign' α).jet word z) ≤
        TB.lossFactor * (eta * cost + c) + TB.lossOffset
  /-- Later-band tail factors have the same fixed factor and offset at every
  numerical loss level. Source: 03-separation.tex:197–202; 04-calculus.tex:425–429. -/
  join_losses : ∀ eta c : ℝ, 0 ≤ eta → 0 ≤ c →
    ∀ i (j : Fin m) (z : ℂ),
    JoinFactorsBoundedAt A E i j z (eta * (A.test i).path.joinCost j z.re + c) →
    ∀ sign (l : Fin m) (α : Space l.val), j < l →
    (A.test i).MainDemandAt S sign ⟨l.castSucc, α⟩ z →
    ∀ word ∈ S.derivatives, z ∈ ((A.test i).geometry.room sign l).domain →
    z ∈ (L i).domain sign ⟨l.castSucc, α⟩ →
      logPlusNorm (((L i).raw sign ⟨l.castSucc, α⟩).jet word z) ≤
        TB.lossFactor * (eta * (A.test i).path.joinCost j z.re + c) + TB.lossOffset

/-- Both relative factors and the stored common precision refer to the same
selected sources. Only occurrences in the admitted part of the output
are compared with the selected input sources.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
structure SharedTailSourceFactorOutput {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)} (B : DifferentiatedPacketBounds A E)
    (TB : Blueprint.TailBoundsOn S V A E B L) (theta : ℝ) : Prop where
  /-- Keep the same function at points with the supplied numerical bounds.
  Source: 04-calculus.tex:356–402,407–429. -/
  pointwise : SymbolPointwiseBounds B TB
  factor_nonnegative : 0 ≤ theta
  common_precision : theta * B.sourcePrecision ≤ TB.sourcePrecision
  /-- A single reserve suffices for all retained joins of this selection.
  Source: 03-separation.tex:187–205 and 04-calculus.tex:417–429. -/
  reserve_dominates : ∃ r : ℝ, B.joinReserve ≤ r ∧ r < 1 ∧
    ∀ i sign j α ha word hw direction q (p : Fin m),
      ((TB.sources i sign j α ha word hw direction).source q).mechanism.joinIndex = some p →
      ∃ s : PacketSourceIndex B.toUniformPacketBounds,
        s.term.mechanism.joinIndex = some p ∧
        s.member = i ∧ s.sign = sign ∧ s.band = j ∧
        (TB.sources i sign j α ha word hw direction).active q ⊆ s.active ∧
        B.joinReserve * (s.term.precision * s.term.costLower) ≤
          r * (((TB.sources i sign j α ha word hw direction).source q).precision *
            ((TB.sources i sign j α ha word hw direction).source q).costLower)
  /-- Each selected source keeps the cost and relative estimates of its
  original term at the points where it contributes.
  Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
  sources_retained : ∀ i sign j α ha word hw direction q,
    ∃ s : PacketSourceIndex B.toUniformPacketBounds,
      s.member = i ∧ s.sign = sign ∧ s.band = j ∧
      HEq ((TB.sources i sign j α ha word hw direction).source q).mechanism s.term.mechanism ∧
      ((TB.sources i sign j α ha word hw direction).source q).cost = s.term.cost ∧
      theta * s.term.precision ≤
        ((TB.sources i sign j α ha word hw direction).source q).precision ∧
      theta * s.term.costLower ≤
        ((TB.sources i sign j α ha word hw direction).source q).costLower ∧
      (TB.sources i sign j α ha word hw direction).active q ⊆ s.active

/-- Select the shared tail before forgetting its source terms. All sources
and transition truncations belong to this literal output record.
Source: 03-separation.tex:174–204; 04-calculus.tex:95–127,356–402. -/
def sharedTailBoundsOf {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {B : DifferentiatedPacketBounds A E} {L : ∀ i, TailEvalOn S V (E i)}
    (h : OwningSymbols.TailBoundsOn S V A E B L) : Blueprint.TailBoundsOn S V A E B L :=
  h.toSharedData

end Hilbert16.IndependentDerivatives
