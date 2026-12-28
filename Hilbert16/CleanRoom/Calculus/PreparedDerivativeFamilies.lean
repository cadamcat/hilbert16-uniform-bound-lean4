import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.LabelGrowthShape
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.CleanRoom.Calculus.DerivativeExactFamily
import Hilbert16.CleanRoom.Calculus.DerivativeRateReply
import Hilbert16.CleanRoom.Calculus.PreparedTerminalSuccessors
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TrackedSuccessorReply
import Hilbert16.CleanRoom.Tools.JointLawSelectedCofinalFamily
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.IndependentDerivatives.DataPlan
import Hilbert16.IndependentDerivatives.DerivHistories
import Hilbert16.IndependentDerivatives.Pending.DerivForwardFamilies
import Hilbert16.Separation.SuccessorFamilies
/-! # Selected derivatives of a prepared family

Attach each derivative history to the base answer that was used for its
family. The ordinary strips, retained angles and the clock comparisons
remain those of the selected base tests.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:46–77,245–313`.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Filter Set Hilbert16.Blueprint Hilbert16.OwningSymbols Hilbert16.PacketCalculus
  Hilbert16.IndependentDerivatives Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}
  {symbols : OwningDerivativeSymbols C} {slot : ComplexDerivativeSlot (n + k)}

/-- An addressed derivative request sits over the base answer actually
used for its tests. -/
structure PreparedDerivativeAnswer (P : PreparedTerminalSuccessors D)
    (K : DerivativeConstruction C symbols slot) where
  base : P.Answer
  reading : PacketRequest m n k b
  prepared : (K.evaluationMap.prepare (derivRaised D K reading)).Refines (P.request base)
  joins : (P.request base).retainedJoins = reading.retainedJoins

namespace PreparedDerivativeAnswer

variable {P : PreparedTerminalSuccessors D} {K : DerivativeConstruction C symbols slot}

def working (a : PreparedDerivativeAnswer P K) : PacketRequest m n k b :=
  (derivRaised D K a.reading).overlay (P.request a.base)

abbrev price (a : PreparedDerivativeAnswer P K) : ℝ :=
  D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivSrc K a.reading))

theorem price_prepared (a : PreparedDerivativeAnswer P K) :
    D.uniform_forward_anchors.growthBound (K.evaluationMap.prepare (derivRaised D K a.reading)) = a.price := by
  rw [derivRaisedPrep_eq]
  exact D.uniform_forward_anchors.growthBound_sameShape _ _ ⟨rfl, rfl, rfl, rfl⟩

theorem side (a : PreparedDerivativeAnswer P K) :
    K.evaluationMap.sideNeed (derivRaised D K a.reading) a.price ≤
      (derivRaised D K a.reading).minimumSideWeight := by
  change K.evaluationMap.sideNeed ((derivSrc K a.reading).raiseSideWeight _) _ ≤
    max (derivSrc K a.reading).minimumSideWeight (derivRaise D K a.reading)
  rw [K.evaluationMap.sideNeed_raiseSideWeight]
  exact le_max_right _ _

variable (cover : PreparedCoverageTransport K.evaluationMap.prepare K.evaluationMap.refines K.evaluationMap.evaluateOn)
  (cutoffs : AmbientCutoffJets K.evaluationMap K.cutoffType)
  (reads : PreparationReadsWords K.evaluationMap.prepare)

local notation "D₁" => (derivativeDataOf C D symbols slot K cover cutoffs reads)

/-- The selected overlay of the addressed base family. -/
def family (a : PreparedDerivativeAnswer P K) (S : ControlledHistoryFamily D (P.request a.base))
    (h : P.admits a.base S) : ControlledHistoryFamily D₁ a.working :=
  let paid := P.growth _ S h _ a.prepared
  derivFamilyOf D K reads S a.prepared a.joins
    (by simpa only [a.price_prepared] using paid.2) (by simpa only [a.price_prepared] using paid.1) a.side

/-- Membership of the derivative's families in its addressed answer.
The common bounds are supplied at the selected family; the states retain
their own singleton bounds. -/
def admits (a : PreparedDerivativeAnswer P K) (T : ControlledHistoryFamily D₁ a.working) : Prop :=
  ∃ (S : ControlledHistoryFamily D (P.request a.base)) (h : P.admits a.base S)
    (B : DifferentiatedPacketBounds (a.family cover cutoffs reads S h).family (a.family cover cutoffs reads S h).evaluation),
    T = { a.family cover cutoffs reads S h with bounds := B }

theorem admits_own (a : PreparedDerivativeAnswer P K) (S : ControlledHistoryFamily D (P.request a.base))
    (h : P.admits a.base S) : a.admits cover cutoffs reads (a.family cover cutoffs reads S h) :=
  ⟨S, h, (a.family cover cutoffs reads S h).bounds, rfl⟩

theorem admits_exact (a : PreparedDerivativeAnswer P K) {T : ControlledHistoryFamily D₁ a.working}
    (h : a.admits cover cutoffs reads T) : T.Exact := by
  obtain ⟨S, cert, B, rfl⟩ := h
  have paid := P.growth _ S cert _ a.prepared
  exact derivFamilyOf_exact_with_bounds D K reads S (P.exact _ S cert) a.prepared a.joins
    (by simpa only [a.price_prepared] using paid.2) (by simpa only [a.price_prepared] using paid.1) a.side B

theorem admits_tail (a : PreparedDerivativeAnswer P K) {T : ControlledHistoryFamily D₁ a.working}
    (h : a.admits cover cutoffs reads T) (N : ℕ) :
    a.admits cover cutoffs reads (T.reindexCofinal (fun i => i + N) (tendsto_add_atTop_nat N)) := by
  obtain ⟨S, cert, B, rfl⟩ := h
  exact ⟨_, P.tail _ S cert N, B.reindex (fun i => i + N), rfl⟩

/-- The selected derivative's growth holds throughout the output
request at the transported, request-level prices. -/
theorem admits_growth (a : PreparedDerivativeAnswer P K) {T : ControlledHistoryFamily D₁ a.working}
    (h : a.admits cover cutoffs reads T) {L : PacketRequest m n k b} (items : L.Refines a.working) :
    PacketLabelGrowth T.family T.evaluation L (derivGrowthBound D K L) ∧
    ∀ q, PacketLabelGrowth ((derivAvailability_def D K reads).state (T.history q)).family
      ((derivAvailability_def D K reads).state (T.history q)).evaluation L (derivGrowthBound D K L) := by
  obtain ⟨S, cert, B, rfl⟩ := h
  rcases items with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
  have grow (X : PacketRequest m n k b) (ref : X.Refines (P.request a.base)) := P.growth _ S cert X ref
  refine ⟨derivOverlay_growth_of_refines D K S a.prepared (fun X ref => (grow X ref).1) hl hu ht hd, fun q => ?_⟩
  exact derivState_growth_of_refines D K ((a.family cover cutoffs reads S cert).history q)
    a.prepared (fun X ref => (grow X ref).2 q) hl hu ht hd

theorem admits_certified (a : PreparedDerivativeAnswer P K) {T : ControlledHistoryFamily D₁ a.working}
    (h : a.admits cover cutoffs reads T) : (D₁).uniform_forward_anchors.certified a.working T := by
  have labels := fun (L : PacketRequest m n k b) (ref : L.GrowthExtension a.working) =>
    (a.admits_growth cover cutoffs reads h ref.refines).1
  obtain ⟨S, cert, B, rfl⟩ := h
  exact ⟨⟨P.request a.base, S,
    ⟨fun _ => rfl, fun e he => ⟨e, he, rfl⟩, fun e he => ⟨e, he, rfl⟩⟩, P.certified _ S cert⟩, labels⟩

/-- Re-evaluate the exact derivative family on the rate view of its
addressed base reply. Its output bounds have no clock comparisons. -/
theorem admits_on_rates (a : PreparedDerivativeAnswer P K) (S : ControlledHistoryFamily D (P.request a.base))
    (h : P.admits a.base S) (rate : SelectedRateEstimates S D.uniform_forward_anchors.growthBound) :
    ∃ B : DifferentiatedPacketBounds (RateFamily.rateFamily (a.family cover cutoffs reads S h).family)
        (a.family cover cutoffs reads S h).evaluation,
      CommonFar (a.family cover cutoffs reads S h).family B.threshold ∧
      NumericalSourceLossesOn (a.family cover cutoffs reads S h).evaluation (RateFamily.bounds B) ∧
      SelectedRateEstimates ({ a.family cover cutoffs reads S h with bounds := RateFamily.bounds B })
        (derivGrowthBound D K) := by
  obtain ⟨bounds, _, growth⟩ := rate
  have prepared : PacketLabelGrowth (RateFamily.rateFamily S.family) S.evaluation
      (K.evaluationMap.prepare (derivRaised D K a.reading)) a.price := by
    simpa only [a.price_prepared] using growth _ a.prepared
  obtain ⟨B, common, losses⟩ := RateFamily.exists_bounds_on_overlay K.evaluationMap a.prepared
    S.family S.evaluation bounds a.price prepared a.side
  refine ⟨B, common, losses, B, rfl, ?_⟩
  intro L fits
  rcases fits with ⟨hl, -, hd, hu, -, -, ht, -, -, -, -, -, -, -⟩
  let L₀ := withShapeOf (derivRaised D K a.reading) L
  have small : L₀.GrowthExtension (derivRaised D K a.reading) := withShapeOf_growthExtension hl hu ht hd
  have prep : (K.evaluationMap.prepare L₀).Refines (P.request a.base) :=
    (K.evaluationMap.prepare_growthExtension _ _ small).refines.trans a.prepared
  have transported := RateFamily.growth_on_overlay K.evaluationMap a.prepared S.family S.evaluation small
    (growth _ prep)
  have same : derivGrowthBound D K L₀ = derivGrowthBound D K L :=
    derivGrowthBound_sameShape D K ⟨rfl, rfl, rfl, rfl⟩
  change PacketLabelGrowth (RateFamily.rateFamily (a.family cover cutoffs reads S h).family)
    (a.family cover cutoffs reads S h).evaluation L₀ (derivGrowthBound D K L₀) at transported
  rw [same] at transported
  exact PacketLabelGrowth.of_sameShape (L' := L₀) ⟨rfl, rfl, rfl, rfl⟩ transported

#print axioms admits_exact
#print axioms admits_tail
#print axioms admits_growth
#print axioms admits_certified
#print axioms admits_on_rates

end PreparedDerivativeAnswer

end Hilbert16.CleanRoom.JointGrowth
