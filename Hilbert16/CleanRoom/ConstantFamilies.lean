import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ConstantPlan
import Hilbert16.CleanRoom.PolynomialCore
import Hilbert16.EliminationCenterPackages.Pending.PolynomialCertifiedRebaseDomains
import Hilbert16.EliminationCenterPackages.Pending.PolynomialCertifiedStartRestrictions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.ForwardGrowth
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.Inputs
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolynomialNextRequest
/-! # The family and source controls of a constant polynomial -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation.Constant

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.PacketCalculus.SourceDemand Hilbert16.InversePackets.DatumEstimates
open Hilbert16.EliminationCenterPackages Hilbert16.OneRateLayers.PathSupply

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (r : ℝ)

/-- The chart's own forward production supplies the family
of a constant, with the original numerical thresholds retained.
Source: `03-separation.tex:91–112,1211–1218`, `04-calculus.tex:223–241,245–313`. -/
theorem starts : CertifiedFamilyStartRestrictions (datum C law r).uniform_forward_anchors :=
  polynomialData_certifiedFamilyStartRestrictions (inputs C) (maps C) (.constant r)
    law.choose (fun i => Fin.elim0 i) law.choose_spec.2.1 law.choose_spec.2.2.2

theorem rebase : CertifiedFamilyRebaseDomains (datum C law r).uniform_forward_anchors :=
  polynomialData_certifiedFamilyRebaseDomains (inputs C) (maps C) (.constant r)
    law.choose (fun i => Fin.elim0 i) law.choose_spec.2.2.1

theorem growth : AvailabilityLabelGrowth (datum C law r).availability
    (datum C law r).uniform_forward_anchors.growthBound := by
  intro history X sub
  let old := law.choose.availability.state history.baseHistory
  exact polynomialForward_labelGrowth (inputs C) (maps C) (.constant r)
    law.choose history.prep_refines old.family old.evaluation
    (law.choose_spec.2.2.2 history.baseHistory) X sub

def rooms : SupplyRooms (core C r) (datum C law r) :=
  polynomialDatumRooms (inputs C) (maps C) (.constant r) law.choose (fun i => Fin.elim0 i) law.choose_spec.1.some.rooms

def evaluate (R : PacketRequest m n k b) {t : PacketTest F n b (sourcePlan C law r R).working}
    (E : PacketEvaluation C t) :
    PacketEvaluation (core C r) (t.weaken (to_source C law r R)) :=
  (mapping C r).evaluateOverlay (prepared C law r R) E

def admission : DatumEvaluationRooms (core C r) (datum C law r) where
  accepts R ι A V :=
    ∃ (tests : ControlledPacketTests F b (sourcePlan C law r R).working ι)
      (source : ∀ q, PacketEvaluation C (tests.test q)),
      law.choose_spec.1.some.evaluations.accepts (demand C law r R) ι tests source ∧
      A = tests.weaken (to_source C law r R) rfl ∧
      HEq V (fun q => evaluate C law r R (source q))

#print axioms starts
#print axioms rebase
#print axioms growth
#print axioms admission

end Hilbert16.CleanRoom.Calculation.Constant
