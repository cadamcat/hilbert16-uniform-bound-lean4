import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DisplayedMonomialCore
import Hilbert16.CleanRoom.ExponentialDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.ExponentialMonomial.DisplayedPlanData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.RequestUnion
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # A common finite request for the monomial and its supporting chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Exponential

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.ExponentialMonomial Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (source : SourceDatum C) (γ : Space m)

/-- The input keeps the output demand and pays for the source
continuation before the monomial is evaluated.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,223–241,315–354`. -/
def ready (R Q : PacketRequest m n k b) : Prop :=
  R.Refines Q ∧ source.path.ready (demandOn C γ source.data R) Q

theorem ready_exists (R : PacketRequest m n k b) :
    ∃ Q, ready C source γ R Q := by
  let V := source.path
  obtain ⟨Q,h⟩ := V.ready_exists (demandOn C γ source.data R)
  have he : Q.retainedJoins = R.retainedJoins := V.ready_input_joins (demandOn C γ source.data R) Q h
  exact ⟨finiteRequestUnion Q R,finiteRequestUnion_refines_right Q R,
    V.ready_union_left (demandOn C γ source.data R) Q R h he.ge⟩

theorem ready_enlarge (R Q Q' : PacketRequest m n k b)
    (h : ready C source γ R Q) (le : Q.Refines Q')
    (joins : Q'.retainedJoins = Q.retainedJoins)
    (buffers : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (safe : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (collar : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    ready C source γ R Q' :=
  ⟨h.1.trans le,source.path.ready_enlarge _ _ _ h.2 le joins buffers safe collar⟩

theorem source_ready {R Q : PacketRequest m n k b} (h : ready C source γ R Q) :
    source.path.ready (demandOn C γ source.data R) (demandOn C γ source.data Q) :=
  source.path.ready_enlarge _ _ _ h.2
    ((displayedSourceRequest_refines F C γ (coeff C) (rep C) Q).trans
      (displayedSourceRequest_growthExtension_base F C γ (coeff C) (rep C) source.data Q).refines)
    rfl (fun _ hp => hp) le_rfl le_rfl

/-- The non-label controls of the displayed working plan are
those of its source plan, including the cost at every angular
join. Source: `04-calculus.tex:46–77,223–241,315–354`. -/
theorem ready_plan {R Q : PacketRequest m n k b} (h : ready C source γ R Q) :
    let D := datumOn C γ source.data
    R.Refines (D.plan Q).working ∧
    (D.plan Q).working.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ (D.plan Q).working.angularBufferPowers) ∧
    (D.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ (D.plan Q).working.collarWindowConstant ∧
    D.coherenceOrder ≤ (D.plan Q).working.jetOrder ∧ PlannedOutputControls D R Q := by
  let V := source.path
  have input := source_ready C source γ h
  exact ⟨h.1.trans ((datumOn C γ source.data).plan Q).refines,
    V.retained_joins (demandOn C γ source.data R) _ input,V.buffer_requests (demandOn C γ source.data R) _ input,
    V.safe_interval (demandOn C γ source.data R) _ input,V.collar_window (demandOn C γ source.data R) _ input,V.order (demandOn C γ source.data R) _ input,
    V.planned (demandOn C γ source.data R) _ h.2⟩

#print axioms ready_exists
#print axioms ready_plan

end Hilbert16.CleanRoom.Calculation.Exponential
