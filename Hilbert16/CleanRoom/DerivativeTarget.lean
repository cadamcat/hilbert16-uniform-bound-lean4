import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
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
import Hilbert16.CleanRoom.DerivativeLiftSample
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.CleanRoom.PaidRestriction
import Hilbert16.CleanRoom.RetainedDerivative
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RetainedLiftEvaluation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
/-! # Actual listed atoms at the points of the returned lift -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.PacketCalculus
open Hilbert16.InversePackets.DatumEstimates
open Set Filter
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (operandPlan C law i Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {atoms : List (PacketAtom (derivativeConstruction C law i).core)}
  {points : ι → ℂ} {cost : ComplexPathLiftControl}
  (L : ComplexPacketLiftFamily (D := factorDatum C law i) (R := derivativeDemand C law i Q)
    A E (sourceAtoms C law i atoms) points cost)

/-- Original band incidence places the point in both required
input domains of the selected interpolant.
Source: `04-calculus.tex:46–77,95–109,692–705`. -/
theorem target_inside (held : LiftedPrefix L) (q : ι)
    (incident : ∃ s j, points q ∈ ((A.test q).geometry.room s j).domain) :
    points q ∈ (L.family.test q).ordinary.domain ∩ (L.family.test q).path.domain := by
  obtain ⟨s,j,inside⟩ := incident
  have returned := held.bands q s j inside
  exact ⟨((L.family.test q).room_ordinary_range returned).1,
    (L.family.test q).geometry.path_domain s j returned⟩

/-- All the factors required at the target of an old raw sample
were requested on the source by the same finite list. They survive
restriction to the common operand domains.
Source: `04-calculus.tex:95–109,223–241,356–402,692–705`. -/
theorem target_atoms (held : LiftedPrefix L) (q : ι)
    (incident : ∃ s j, points q ∈ ((A.test q).geometry.room s j).domain)
    (old : PacketEvaluation (derivativeConstruction C law i).core
      ((A.test q).weaken (derivative_inputs C law i Q)))
    (paid : paidAt C law i (E q) old)
    (a : PacketAtom (derivativeConstruction C law i).core) (ha : a ∈ atoms)
    (sample : points q ∈ a.domain old) (R : PacketRequest m n k b)
    (same : L.request = derivativeDemand C law i R) :
    ∃ (t : PacketTest F n b (operandPlan C law i R).working)
      (source : PacketEvaluation C t), HEq (L.family.test q) t ∧ HEq (L.evaluation q) source ∧
      points q ∈ a.domain (retainedEvaluation C law i R source) ∧
      ∀ (u : RepresentativeAt a.function (a.evaluation old).lift ((A.test q).input (points q)))
        (v : RepresentativeAt a.function
          (a.evaluation (retainedEvaluation C law i R source)).lift (t.input (points q))),
        a.function.value u.representative =ᶠ[𝓝 ((A.test q).input (points q))]
          a.function.value v.representative := by
  let K := derivativeConstruction C law i
  have le : (K.evaluationMap.prepare
      (derivativeMonotoneRaised (factorDatum C law i) K R)).Refines
      ((factorDatum C law i).plan L.request).working := by
    rw [same]
    exact derivativeMonotoneForward_refines (factorDatum C law i) K R
  have inside := target_inside C law i L held q incident
  have previous := continued_atom law i L q old paid a ha sample (L.input q) inside le
  have factors : ∀ v ∈ extraAtoms C law i a, points q ∈ v.domain (L.evaluation q) :=
    fun v hv => L.domains q v (mem_extraAtoms C law i ha v hv)
  cases L with
  | mk demand family evaluation covers order supply history req test lifts freeLog
      jets input anchor ready bound small geometry poly buffer domains germs =>
    change demand = derivativeDemand C law i R at same
    subst demand
    refine ⟨family.test q,evaluation q,HEq.rfl,HEq.rfl,
      paidSample C law i R (evaluation q) (retainedDerivative C law i R (evaluation q))
        a previous.1 factors,?_⟩
    rw [retained_atom_lift C law i R (evaluation q) a]
    exact previous.2

#print axioms target_inside
#print axioms target_atoms

end Hilbert16.CleanRoom.Calculation
