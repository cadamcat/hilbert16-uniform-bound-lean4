import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LaterTailAtlas
import Hilbert16.Blueprint.FlagCalculus.TailEvaluationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.SourceControls.BackstepStable
import Hilbert16.IndependentDerivatives.SourceControls.DerivativeSupportedSource
import Hilbert16.IndependentDerivatives.SourceControls.TailFactors
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Bounds
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Carrier
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.History
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Projection
import Hilbert16.InversePackets.ImplicitTrial.OperationalLaterTailData.Requests
import Hilbert16.OwningSymbols.Tails
/-! # Conversion of a jointly supported operational tail to later data -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.Blueprint
open Set Classical Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {W S : PacketRequest m n k b} {C : PacketCore Tag F n b} {V : PacketAtlas Tag F n b}
  {ι : Type} {A : ControlledPacketTests F b W ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {B : DifferentiatedPacketBounds A E}
  {L : ∀ i, TailEvalOn S V (E i)} {theta : ℝ}

/-- The selected source on the actual paid occurrence can use the
original cutoff evaluations, retaining its exact decomposition and
every numerical precision. -/
def TailSourcesOn.originalCutoffs {T : PacketTest F n b W} {P : PacketEvaluation C T}
    {M : TailEvalOn S V P} {sign : Bool} {j : Fin m} {α : Space j.val}
    {w : List (ComplexDerivativeSlot (n+k))} {d : DefectDirection (n+k)} {H : RateThreshold m}
    (D : TailSourcesOn M sign j α w d H)
    (paid : ∀ q, D.active q ⊆ (D.source q).mechanism.region P sign) :
    TailSourcesOn M sign j α w d H where
  count := D.count
  cutoff := fun _ c => ⟨P.cutoffDomain c,P.cutoff c⟩
  source := fun q => derivativeTerm D q (paid q)
  domain := D.domain
  exact_sum := by
    intro z hz
    rw [D.exact_sum z hz]
    apply Finset.sum_congr rfl
    intro q hq
    exact (derivativeTerm_value D q (paid q) hz).symm
  root_count := D.root_count

/-- All source uses of the selected tail can be restricted to the
original supported cutoff or selected join occurrence simultaneously. -/
def _root_.Hilbert16.OwningSymbols.TailLabelBoundsOn.originalCutoffs
    (TB : TailLabelBoundsOn S V A E B L) (h : TailSourceFactorOutput B TB theta) :
    TailLabelBoundsOn S V A E B L where
  constant := TB.constant
  constant_positive := TB.constant_positive
  threshold := TB.threshold
  threshold_expressions := TB.threshold_expressions
  cap_control := TB.cap_control
  coverage := TB.coverage
  threshold_base := TB.threshold_base
  growth := TB.growth
  side_growth := TB.side_growth
  safe_columns := TB.safe_columns
  sourceCount := TB.sourceCount
  sourcePrecision := TB.sourcePrecision
  sourcePrecision_positive := TB.sourcePrecision_positive
  sources := fun i sign j α ha w hw d =>
    (TB.sources i sign j α ha w hw d).originalCutoffs (derivativeTerm_paid h i sign j α ha w hw d)
  source_count := TB.source_count
  source_precision := TB.source_precision
  source_prefactor := TB.source_prefactor
  source_cost := TB.source_cost
  lossFactor := TB.lossFactor
  lossFactor_nonnegative := TB.lossFactor_nonnegative
  lossOffset := TB.lossOffset
  lossOffset_nonnegative := TB.lossOffset_nonnegative
  losses := TB.losses
  join_losses := TB.join_losses

end Hilbert16.Blueprint

namespace Hilbert16.InversePackets.OperationalLaterTailData
open Set Classical Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {p : Fin m}
  {g : Bool → LiftedFunction Tag (n+k)} (T : PacketTailCore C D p 0 g)
  {theta : PacketRequest m n k b → ℝ}

/-- Canonical source truncations together with retained actual source
origins give the jointly supported choice on every selected later
history. Source: 04-calculus.tex:101–127,356–402,407–429. -/
theorem supportedChoices_of_sourceTruncated
    (stable : TailBackstepStable T) (control : SourceTruncatedTailFactorTransport T theta) :
    History.SupportedChoices stable := by
  intro h guard grow side
  let B := D.availability.state h.base
  obtain ⟨TB,origin,truncation⟩ := control h.aligned (laterPart_prefix p h.preparation.plan.working) guard
    B.request (h.aligned_refines stable) Unit B.family B.evaluation B.bounds (growthConstant T h.preparation) grow side
  let TB' : Hilbert16.OwningSymbols.TailBoundsOn
      (tailRequested p 0 h.aligned) T.atlas B.family B.evaluation B.bounds (h.rawTail stable) :=
    { TB with toTailLabelBoundsOn := TB.toTailLabelBoundsOn.originalCutoffs origin }
  refine ⟨TB',truncation,?_⟩
  intro i sign j α htail ha w hw direction
  dsimp only
  intro q
  exact ((TB'.sources i sign j α (laterLabel h.labels_requested h.uses_requested htail ha) w hw direction).source q).support

#print axioms supportedChoices_of_sourceTruncated

end Hilbert16.InversePackets.OperationalLaterTailData
