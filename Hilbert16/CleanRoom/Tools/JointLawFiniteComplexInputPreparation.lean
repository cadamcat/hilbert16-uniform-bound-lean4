import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.InterpolationReady
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Restriction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # A finite ready input chosen for each complex output request -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C}

/-- Fix the output and its extra native demands before any controlled
family. The input reads those demands at every enrichment that pays
the selected baseline and retains its joins.
Source: 03-separation.tex:91–112,132–172,187–205,1211–1218;
04-calculus.tex:46–77,223–241,695–713. -/
structure FiniteComplexInputPreparation (data : PacketData C)
    (native : PacketRequest m n k b → PacketRequest m n k b → Prop) where
  demand : PacketRequest m n k b → PacketRequest m n k b
  pays : ∀ R, PaysFiniteRequest R (demand R)
  joins : ∀ R, (demand R).retainedJoins = R.retainedJoins
  prepared : ∀ R Q, PaysFiniteRequest (demand R) Q → Q.retainedJoins = R.retainedJoins →
    plannedComplexRetargetingReady data R Q ∧ native R Q

variable {native : PacketRequest m n k b → PacketRequest m n k b → Prop}

/-- Choose the finite baselines before selecting any test family. -/
def FiniteComplexInputPreparation.choose
    (offers : ∀ R, ∃ B, PaysFiniteRequest R B ∧ B.retainedJoins = R.retainedJoins ∧
      ∀ Q, PaysFiniteRequest B Q → Q.retainedJoins = R.retainedJoins →
        plannedComplexRetargetingReady data R Q ∧ native R Q) :
    FiniteComplexInputPreparation data native where
  demand R := (offers R).choose
  pays R := (offers R).choose_spec.1
  joins R := (offers R).choose_spec.2.1
  prepared R := (offers R).choose_spec.2.2

variable (P : FiniteComplexInputPreparation data native)

def FiniteComplexInputPreparation.ready (R Q : PacketRequest m n k b) : Prop :=
  PaysFiniteRequest (P.demand R) Q ∧ Q.retainedJoins = R.retainedJoins

theorem FiniteComplexInputPreparation.ready_exists (R : PacketRequest m n k b) :
    ∃ Q, P.ready R Q :=
  ⟨P.demand R, ⟨(P.demand R).refines_refl, fun _ h => h, le_rfl, le_rfl⟩, P.joins R⟩

theorem FiniteComplexInputPreparation.ready_enlarge {R Q W : PacketRequest m n k b}
    (ready : P.ready R Q) (larger : PaysFiniteRequest Q W) (joins : W.retainedJoins = Q.retainedJoins) :
    P.ready R W :=
  ⟨ready.1.trans larger, joins.trans ready.2⟩

theorem FiniteComplexInputPreparation.readiness {R Q : PacketRequest m n k b} (ready : P.ready R Q) :
    plannedComplexRetargetingReady data R Q ∧ native R Q :=
  P.prepared R Q ready.1 ready.2

/-- The selected input pays the actual datum's angular, order and join
guards. Its native obligations are also retained on the same input.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,223–241. -/
theorem FiniteComplexInputPreparation.ready_spec {R Q : PacketRequest m n k b} (ready : P.ready R Q) :
    R.Refines (data.plan Q).working ∧
    (data.plan Q).working.retainedJoins = R.retainedJoins ∧
    (∀ p ∈ R.angularBufferPowers, p ∈ (data.plan Q).working.angularBufferPowers) ∧
    (data.plan Q).working.safeIntervalLength ≤ R.safeIntervalLength ∧
    R.collarWindowConstant ≤ (data.plan Q).working.collarWindowConstant ∧
    data.coherenceOrder ≤ (data.plan Q).working.jetOrder ∧
    PlannedOutputControls data R Q ∧ native R Q :=
  let prepared := P.readiness ready
  let guards := complexSupplyReady_spec data R Q prepared.1.1.1.1
  ⟨guards.1, guards.2.1, guards.2.2.1, guards.2.2.2.1, guards.2.2.2.2.1,
    guards.2.2.2.2.2, prepared.1.1.2, prepared.2⟩

#print axioms FiniteComplexInputPreparation.choose
#print axioms FiniteComplexInputPreparation.ready_exists
#print axioms FiniteComplexInputPreparation.ready_enlarge
#print axioms FiniteComplexInputPreparation.ready_spec

end Hilbert16.CleanRoom.JointGrowth
