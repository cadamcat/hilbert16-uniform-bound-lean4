import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeAdmission
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativePathGrowth
import Hilbert16.CleanRoom.DerivativePathSupply
import Hilbert16.CleanRoom.DerivativePaths
import Hilbert16.CleanRoom.DerivativeReadiness
import Hilbert16.CleanRoom.DerivativeTarget
import Hilbert16.CleanRoom.FactorContinuation
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.RetainedDerivative
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
/-! # Interpolating the selected derivative on the original histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open Set Filter
open scoped Topology

open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (operandPlan C law i Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {atoms : List (PacketAtom (derivativeConstruction C law i).core)}
  {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := factorDatum C law i) (R := derivativeDemand C law i Q)
    A E (sourceAtoms C law i atoms) points cost)

/-- Lift the derivative on the exact family returned by the
original continuation. Its history extends at the original
source's finite preparation for each later derivative demand.
Every sample retains the original determination and germ.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:223–241,288–310,356–402,692–705`. -/
theorem derivative_interpolation (held : LiftedPrefix L)
    (R : PacketRequest m n k b) (same : L.request = derivativeDemand C law i R)
    (rooms : (factorContinuation C law i).rooms.familyRoom L.request ι L.family)
    (accepted : (factorContinuation C law i).evaluations.accepts L.request ι L.family L.evaluation)
    (old : ∀ q, PacketEvaluation (derivativeConstruction C law i).core
      ((A.test q).weaken (derivative_inputs C law i Q)))
    (paid : ∀ q, paidAt C law i (E q) (old q))
    (samples : ∀ q a, a ∈ atoms → points q ∈ a.domain (old q))
    (incident : ∀ q, ∃ s j, points q ∈ ((A.test q).geometry.room s j).domain) :
    ∃ B : ComplexPacketLiftFamily (D := derivativeDatum C law i) (R := Q)
        (A.weaken (derivative_inputs C law i Q) rfl) old atoms points cost,
      B.request = R ∧ (derivativeRooms C law i).familyRoom B.request ι B.family ∧
      (derivativeAdmission C law i).accepts B.request ι B.family B.evaluation ∧
      LiftedPrefix B ∧ B.supply = derivativePathSupply C law i L held ∧ ∀ q,
        (B.family.test q).ordinary.value = (L.family.test q).ordinary.value ∧
        (B.family.test q).ordinary.real_reference = (L.family.test q).ordinary.real_reference := by
  let supply := derivativePathSupply C law i L held
  have growth := derivativePathSupply_growth C law i L held
  have selected (q : ι) (a : PacketAtom (derivativeConstruction C law i).core) (ha : a ∈ atoms) :=
    target_atoms C law i L held q (incident q) (old q) (paid q) a ha (samples q a ha) R same
  cases L with
  | mk demand family evaluation covers order service history req test lifts freeLog
      jets input anchor ready bound small geometry poly buffer domains germs =>
    change demand = derivativeDemand C law i R at same
    subst demand
    let V : ComplexPacketLiftFamily (D := factorDatum C law i) (R := derivativeDemand C law i Q)
        A E (sourceAtoms C law i atoms) points cost :=
      ⟨_,family,evaluation,covers,order,service,history,req,test,lifts,freeLog,
        jets,input,anchor,ready,bound,small,geometry,poly,buffer,domains,germs⟩
    let B := family.weaken (derivative_inputs C law i R) rfl
    let out := fun q => retainedEvaluation C law i R (evaluation q)
    let path := fun q => pathInitial C law i V R (history q) (req q)
    have actual (q : ι) := pathInitial_spec C law i V held R (history q) (req q)
      (family.test q) (test q)
    have target (q : ι) (a : PacketAtom (derivativeConstruction C law i).core) (ha : a ∈ atoms) :
        points q ∈ a.domain (out q) ∧
        ∀ (u : RepresentativeAt a.function (a.evaluation (old q)).lift ((A.test q).input (points q)))
          (v : RepresentativeAt a.function (a.evaluation (out q)).lift ((B.test q).input (points q))),
          a.function.value u.representative =ᶠ[𝓝 ((A.test q).input (points q))]
            a.function.value v.representative := by
      obtain ⟨t,Z,ht,hz,ok,agree⟩ := selected q a ha
      have et : family.test q = t := eq_of_heq ht
      subst t
      have ez : evaluation q = Z := eq_of_heq hz
      subst Z
      exact ⟨ok,agree⟩
    have marks (q : ι) : ((supply.state (path q)).evaluation ()).lift = (out q).lift := by
      let K := derivativeConstruction C law i
      let h := derivativeMonotoneForward_refines (factorDatum C law i) K R
      exact (actual q).2.2.trans ((lifts q).trans
        (K.evaluationMap.evaluateOverlay_lift h (evaluation q)).symm)
    let lifted : ComplexPacketLiftFamily (D := derivativeDatum C law i) (R := Q)
        (A.weaken (derivative_inputs C law i Q) rfl) old atoms points cost :=
      ⟨R,B,out,covers,order,supply,path,fun q => (actual q).1,fun q => (actual q).2.1,marks,
        freeLog,jets,input,anchor,ready,bound,small,geometry,poly,buffer,
        fun q a ha => (target q a ha).1,fun q a ha => (target q a ha).2⟩
    have kept : (derivativeRooms C law i).familyRoom R ι B := by
      change (factorContinuation C law i).rooms.familyRoom (derivativeDemand C law i R) ι
        (family.weaken (PacketRequest.refines_refl _) rfl)
      rw [sameCut_family]
      exact rooms
    exact ⟨lifted,rfl,kept,⟨family,evaluation,accepted,rfl,
      fun q => retained_paid C law i R (evaluation q)⟩,
      ⟨growth, fun q s j hz =>
        (family.test q).mem_weaken_domain_of_backstep (derivative_inputs C law i R) rfl
          (held.bands q s j ((A.test q).weaken_domain_subset (derivative_inputs C law i Q) hz))⟩,
      rfl,fun _ => ⟨rfl,rfl⟩⟩

#print axioms derivative_interpolation

end Hilbert16.CleanRoom.Calculation
