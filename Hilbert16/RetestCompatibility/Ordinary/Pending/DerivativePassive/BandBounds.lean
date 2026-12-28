import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.NumericalLossFactors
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
import Hilbert16.OwningSymbols.Tails
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.BandEvaluation
/-! # Label and source bounds under transport of band evaluations -/

noncomputable section

namespace Hilbert16.RetestCompatibility.DerivativePassive

open Hilbert16.Blueprint Hilbert16.OwningSymbols

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : PacketCore Tag F n b} {S R : PacketRequest m n k b}
    {V W : PacketAtlas Tag F n b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (E : ∀ a, PacketEvaluation C (A.test a))
    (B : DifferentiatedPacketBounds A E) (L : ∀ a, TailEvalOn S V (E a)) (d : ℕ)
    (hraw : ∀ sign (α : PacketLabel m), α.1.val ≤ d → W.raw sign α = V.raw sign α)
    (hlabels : ∀ sign (α : PacketLabel m), (sign, α) ∈ S.labels → α.1.val ≤ d)
    (huses : ∀ u ∈ S.domainUses, u.label.1.val ≤ d)

/-- Label bounds, defects and source pullbacks only read the retained jets;
loss estimates also use the inclusion of the transported domains. -/
def bandLabelBoundsTransport (Q : TailLabelBoundsOn S V A E B L) :
    TailLabelBoundsOn S W A E B (fun a => bandEvalTransport d (L a) hraw hlabels huses) where
  constant := Q.constant
  constant_positive := Q.constant_positive
  threshold := Q.threshold
  threshold_expressions := Q.threshold_expressions
  threshold_base := Q.threshold_base
  growth := Q.growth
  side_growth := Q.side_growth
  safe_columns := Q.safe_columns
  cap_control := Q.cap_control
  coverage := by
    intro a sign α z hw use
    have hlev : α.1.val ≤ d := by
      rcases use.requestedMainLabel with hl | ⟨v, hv, _, _, he, _⟩
      · exact hlabels sign α hl
      · rw [← he]
        exact huses v hv
    change z ∈ bandEvalDomain d (L a) sign α
    rw [bandEvalDomain, if_pos hlev]
    exact Q.coverage a sign α z hw use
  sourceCount := Q.sourceCount
  sourcePrecision := Q.sourcePrecision
  sourcePrecision_positive := Q.sourcePrecision_positive
  sources := fun a sign j α ha word hw direction => {
    count := (Q.sources a sign j α ha word hw direction).count
    cutoff := (Q.sources a sign j α ha word hw direction).cutoff
    source := (Q.sources a sign j α ha word hw direction).source
    domain := by
      have hlev : (⟨j.castSucc, α⟩ : PacketLabel m).1.val ≤ d := by
        rcases ha with hl | ⟨v, hv, _, _, he, _⟩
        · exact hlabels sign _ hl
        · rw [← he]
          exact huses v hv
      simpa only [bandEvalTransport, bandEvalDomain, if_pos hlev] using
        (Q.sources a sign j α ha word hw direction).domain
    exact_sum := (Q.sources a sign j α ha word hw direction).exact_sum
    root_count := (Q.sources a sign j α ha word hw direction).root_count }
  source_count := Q.source_count
  source_precision := Q.source_precision
  source_prefactor := Q.source_prefactor
  source_cost := Q.source_cost
  lossFactor := Q.lossFactor
  lossFactor_nonnegative := Q.lossFactor_nonnegative
  lossOffset := Q.lossOffset
  lossOffset_nonnegative := Q.lossOffset_nonnegative
  losses := by
    intro eta c heta hc a sign j z cost hz hnum hscale sign' α hα word hw hdom
    exact Q.losses eta c heta hc a sign j z cost hz hnum hscale sign' α hα word hw
      (bandEvalTransport_lossDomain d (L a) hraw hlabels huses sign' α hdom)
  join_losses := by
    intro eta c heta hc a j z hjoin sign l α hjl hα word hw hz hdom
    exact Q.join_losses eta c heta hc a j z hjoin sign l α hjl hα word hw hz
      (bandEvalDomain_subset d (L a) sign ⟨l.castSucc, α⟩ hdom)

/-- Once the owning transitions have been transported, the remaining
bounds are the label and source transport above. -/
def bandBoundsTransport (Q : Hilbert16.OwningSymbols.TailBoundsOn S V A E B L)
    (transitions : ∀ t ∈ S.transitions,
      Hilbert16.OwningSymbols.TailTransitionOn S W A E
        (fun a => bandEvalTransport d (L a) hraw hlabels huses)
        t Q.transitionThreshold Q.transitionConstant) :
    Hilbert16.OwningSymbols.TailBoundsOn S W A E B (fun a => bandEvalTransport d (L a) hraw hlabels huses) where
  toTailLabelBoundsOn := bandLabelBoundsTransport A E B L d hraw hlabels huses
    Q.toTailLabelBoundsOn
  transitionThreshold := Q.transitionThreshold
  transitionThreshold_expressions := Q.transitionThreshold_expressions
  transitionConstant := Q.transitionConstant
  transition := transitions

end Hilbert16.RetestCompatibility.DerivativePassive
