import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeAdmission
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.FactorContinuation
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneLiftReadiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneSourceData
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
/-! # Common readiness for the derivative and its original inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

def derivativeRooms : SupplyRooms (derivativeConstruction C law i).core
    (derivativeDatum C law i) :=
  derivativeMonotoneSourceRestrictedData_testwise (factorDatum C law i)
    (derivativeConstruction C law i) (derivative_prepared_words C law i)
    (derivative_prepared_coverage C law i) (derivative_background C law i)
    (derivative_cutoff C law i) (factorContinuation C law i)

def derivativeReady :=
  derivativeMonotoneLiftReady (factorDatum C law i) (derivativeConstruction C law i)
    (factorContinuation C law i)

theorem derivativeReady_exists (R : PacketRequest m n k b) :
    ∃ Q, derivativeReady C law i R Q :=
  derivativeMonotoneLiftReady_exists _ _ _ R

theorem derivativeReady_enlarge {R Q Q' : PacketRequest m n k b}
    (ready : derivativeReady C law i R Q) (h : Q.Refines Q')
    (joins : Q'.retainedJoins = Q.retainedJoins)
    (buffer : ∀ p ∈ Q.angularBufferPowers, p ∈ Q'.angularBufferPowers)
    (interval : Q'.safeIntervalLength ≤ Q.safeIntervalLength)
    (window : Q.collarWindowConstant ≤ Q'.collarWindowConstant) :
    derivativeReady C law i R Q' :=
  derivativeMonotoneLiftReady_enlarge _ _ _ ready h joins buffer interval window

theorem derivativeReady_inputs {R Q : PacketRequest m n k b}
    (ready : derivativeReady C law i R Q) :
    (factorContinuation C law i).ready (derivativeDemand C law i R) (derivativeDemand C law i Q) :=
  derivativeMonotoneLiftReady_base _ _ _ ready

/-- All numerical controls of the selected derivative, including the
identification order, come from a single common enlarged request.
Source: `04-calculus.tex:46–77,223–241,356–402`. -/
theorem derivativeReady_plan {R Q : PacketRequest m n k b}
    (ready : derivativeReady C law i R Q) :
    let D := derivativeDatum C law i
    R.Refines (D.plan Q).working ∧
    (D.plan Q).working.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ (D.plan Q).working.angularBufferPowers) ∧
    (D.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ (D.plan Q).working.collarWindowConstant ∧
    D.coherenceOrder ≤ (D.plan Q).working.jetOrder ∧ PlannedOutputControls D R Q :=
  derivativeMonotoneLiftReady_output (factorDatum C law i)
    (derivativeConstruction C law i) (derivative_prepared_words C law i)
    (derivative_prepared_coverage C law i) (derivative_background C law i)
    (derivative_cutoff C law i) (factorContinuation C law i) ready

#print axioms derivativeReady_inputs
#print axioms derivativeReady_plan

end Hilbert16.CleanRoom.Calculation
