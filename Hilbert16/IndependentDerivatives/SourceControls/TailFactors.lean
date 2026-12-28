import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
/-! # Source factors on the same selected tail bounds

Source: 03-separation.tex:174–204; 04-calculus.tex:356–402,407–452.
-/

noncomputable section

namespace Hilbert16.IndependentDerivatives

open Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Both relative factors and the stored common precision refer to the same
selected sources. Only occurrences in the admitted part of the output
are compared with the selected input sources.
Source: 03-separation.tex:174–205 and 04-calculus.tex:407–429. -/
structure TailSourceFactorOutput {S : PacketRequest m n k b} {V : PacketAtlas Tag F n b}
    {C : PacketCore Tag F n b} {W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    {L : ∀ i, TailEvalOn S V (E i)} (B : DifferentiatedPacketBounds A E)
    (TB : TailLabelBoundsOn S V A E B L) (theta : ℝ) : Prop where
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

/-- Fix the factor from the finite demand before the family and select the
actual full tail bounds and their source certificate together. -/
def TailFactorTransport {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
    {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (theta : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (T.demand R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (T.demand R hR) K → T.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : Hilbert16.OwningSymbols.TailBoundsOn (tailRequested p π R) T.atlas A E B
          (fun i => T.evaluate R hR W hW (A.test i) (E i)),
        TailSourceFactorOutput B TB.toTailLabelBoundsOn (theta R)

/-- Source factors and canonical transition truncations belong to one selected
bound witness, before either property is forgotten. -/
def SourceTruncatedTailFactorTransport {C : PacketCore Tag F n b} {D : PacketData C}
    {p : Fin m} {π : Space p.val} {g : Bool → LiftedFunction Tag (n + k)}
    (T : PacketTailCore C D p π g) (theta : PacketRequest m n k b → ℝ) : Prop :=
  ∀ (R : PacketRequest m n k b) (hR : PrefixTailRequest p π R) (hG : TailUsesGuarded R)
    (W : PacketRequest m n k b) (hW : (T.demand R hR).Refines W) (ι : Type)
    (A : ControlledPacketTests F b W ι) (E : ∀ i, PacketEvaluation C (A.test i))
    (B : DifferentiatedPacketBounds A E) (K : ℝ),
    PacketLabelGrowth A E (T.demand R hR) K → T.sideNeed R K ≤ R.minimumSideWeight →
      ∃ TB : Hilbert16.OwningSymbols.TailBoundsOn (tailRequested p π R) T.atlas A E B
          (fun i => T.evaluate R hR W hW (A.test i) (E i)),
        TailSourceFactorOutput B TB.toTailLabelBoundsOn (theta R) ∧
          ∀ t ht, (TB.transition t ht).truncation =
            sourcePrefixTruncation T.atlas.tree t.sign t.band t.prefixValues t.budget

end Hilbert16.IndependentDerivatives
