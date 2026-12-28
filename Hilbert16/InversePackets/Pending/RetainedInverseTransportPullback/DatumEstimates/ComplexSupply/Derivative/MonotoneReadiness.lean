import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedPreparation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Readiness at the paying requests of monotone derivative plans

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,223–241.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint Hilbert16.IndependentDerivatives

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {S : OwningDerivativeSymbols C}
  {slot : ComplexDerivativeSlot (n + k)}

/-- Readiness asks only finite refinement, retained angular controls, the
actual output plan's numerical controls, and two fixed order floors. -/
def derivativeMonotoneReady (D : PacketData C) (K : DerivativeConstruction C S slot)
    (jet taylor : ℕ) (R Q : PacketRequest m n k b) : Prop :=
  R.Refines Q ∧ Q.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ Q.angularBufferPowers) ∧
    Q.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ Q.collarWindowConstant ∧
    PlannedOutputControls D (derivativeMonotoneBaseRequest D K R) Q ∧
    jet ≤ Q.jetOrder ∧ taylor ≤ Q.taylorOrder

/-- The planned retained joins equal the original requested joins. -/
theorem derivativeMonotonePlan_joins (D : PacketData C)
    (K : DerivativeConstruction C S slot) (R : PacketRequest m n k b) :
    (derivativeMonotonePlan D K R).working.retainedJoins = R.retainedJoins :=
  (D.availability.initial_joins _).trans
    (derivativeMonotonePrepared_controlsLoose K R).retainedJoins

/-- A ready input can be selected without changing any ordinary-domain
requirements of the output request. -/
theorem derivativeMonotoneReady_exists (D : PacketData C)
    (K : DerivativeConstruction C S slot) (jet taylor : ℕ)
    (R : PacketRequest m n k b) :
    ∃ Q, derivativeMonotoneReady D K jet taylor R Q ∧
      Q.ordinaryDomainRequirements = R.ordinaryDomainRequirements := by
  let P := (derivativeMonotonePlan D K R).working
  let Q := plannedPreparation R P (max jet taylor)
  have href : R.Refines Q := plannedPreparation_refines
    (derivativeMonotonePlan D K R).refines.2.2.2.2.1
    (derivativeMonotonePlan D K R).refines.2.2.2.2.2.1
    (derivativeMonotonePlan D K R).refines.2.2.2.2.2.2.2.2.2.2.1 _
  have horders := plannedPreparation_orders R P (max jet taylor)
  exact ⟨Q, ⟨href, rfl, (derivativeMonotonePlan D K R).buffer_requests,
    (derivativeMonotonePlan D K R).safe_interval,
    (derivativeMonotonePlan D K R).collar_window,
    plannedPreparation_controls D (derivativeMonotoneBaseRequest D K R) R _,
    (Nat.le_max_left _ _).trans horders.1, (Nat.le_max_right _ _).trans horders.2⟩, rfl⟩

/-- Readiness survives every permitted enlargement of the input request. -/
theorem derivativeMonotoneReady_enlarge (D : PacketData C)
    (K : DerivativeConstruction C S slot) {jet taylor : ℕ}
    {R Q Q' : PacketRequest m n k b}
    (h : derivativeMonotoneReady D K jet taylor R Q) (hQQ' : Q.Refines Q')
    (hjoin : Q'.retainedJoins = Q.retainedJoins)
    (hbuf : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (hsafe : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (hcollar : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    derivativeMonotoneReady D K jet taylor R Q' := by
  rcases h with ⟨hr, hj, hb, hs, hc, hp, hjet, htaylor⟩
  have href := hr.trans hQQ'
  rcases hQQ' with ⟨_, _, _, _, hw, he, _, _, hj', ht', hback, _, _, _⟩
  rcases hp with ⟨pw, pe, pb, ps, pc, pj, pt, pback⟩
  exact ⟨href, hjoin.trans hj, fun p h => hbuf p (hb p h), hsafe.trans hs,
    hc.trans hcollar,
    ⟨pw.trans hw, fun j => (he j).trans (pe j), fun p h => hbuf p (pb p h),
      hsafe.trans ps, pc.trans hcollar, pj.trans hj', pt.trans ht', pback.trans hback⟩,
    hjet.trans hj', htaylor.trans ht'⟩

/-- The ready input serves the fixed output plan at the original identifying
order and retains its requested joins. -/
theorem derivativeMonotoneReady_plan (D : PacketData C)
    (K : DerivativeConstruction C S slot) (V : RoomComplexPathSupply C D)
    {jet taylor : ℕ} {R Q : PacketRequest m n k b}
    (h : derivativeMonotoneReady D K jet taylor R Q)
    (hbase : V.ready (derivativeMonotoneBaseRequest D K R) (derivativeMonotoneBaseRequest D K Q)) :
    R.Refines (derivativeMonotonePlan D K Q).working ∧
      (derivativeMonotonePlan D K Q).working.retainedJoins = R.retainedJoins ∧
      D.coherenceOrder ≤ (derivativeMonotonePlan D K Q).working.jetOrder :=
  ⟨h.1.trans (derivativeMonotonePlan D K Q).refines,
    (derivativeMonotonePlan_joins D K Q).trans h.2.1, V.order _ _ hbase⟩

end Hilbert16.InversePackets.DatumEstimates
