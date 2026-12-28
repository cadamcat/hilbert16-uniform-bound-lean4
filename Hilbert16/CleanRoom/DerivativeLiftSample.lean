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
import Hilbert16.CleanRoom.DerivativeCoverage
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RetainedLiftEvaluation
import Hilbert16.LocalElimination.TestLaws
/-! # The entire derivative atom list at a matched target -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Filter Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore T F n b} (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  {Q : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b (operandPlan C law i Q).working ι}
  {E : ∀ a, PacketEvaluation C (A.test a)}
  {atoms : List (PacketAtom (derivativeConstruction C law i).core)}
  {points : ι → ℂ} {cost : ComplexPathLiftControl}

/-- At a sample of the derivative operation use the exact returned
source for all the old atoms, all mixed factors and every band
representative. Source: `04-calculus.tex:95–109,223–241,356–402,
692–705`. -/
theorem continued_atom
    (L : ComplexPacketLiftFamily (D := factorDatum C law i) (R := derivativeDemand C law i Q)
      A E (sourceAtoms C law i atoms) points cost)
    (q : ι) {U : PacketRequest m n k b} {u : PacketTest F n b U}
    (old : PacketEvaluation (derivativeConstruction C law i).core u)
    (paid : paidAt C law i (E q) old)
    (a : PacketAtom (derivativeConstruction C law i).core) (ha : a ∈ atoms)
    (sample : points q ∈ a.domain old)
    (input : (L.family.test q).input (points q) = u.input (points q))
    (inside : points q ∈ (L.family.test q).ordinary.domain ∩ (L.family.test q).path.domain)
    {R : PacketRequest m n k b}
    (le : ((derivativeConstruction C law i).evaluationMap.prepare R).Refines
      ((factorDatum C law i).plan L.request).working) :
    let out := derivativeRetainedLiftEvaluation (derivativeConstruction C law i)
      (derivative_root C law i) (derivative_cutoff C law i) le (L.evaluation q)
    points q ∈ a.domain out ∧
    ∀ (r : RepresentativeAt a.function (a.evaluation old).lift (u.input (points q)))
      (s : RepresentativeAt a.function (a.evaluation out).lift ((L.family.test q).input (points q))),
      a.function.value r.representative =ᶠ[𝓝 (u.input (points q))] a.function.value s.representative := by
  let J := derivativeConstruction C law i
  have coverage (sign : Bool) (α : PacketLabel m) (eq : a = .raw sign α)
      (_ : α ≠ PacketLabel.root m) :
      DerivativeRawSampleAgreement J le (L.evaluation q) old sign α (points q) := by
    subst a
    have factors : ∀ v ∈ derivativeAtoms C law i sign α, v ∈ sourceAtoms C law i atoms :=
      mem_extraAtoms C law i ha
    exact derivative_coverage law i L q sign α factors le old
      (derivative_cutoff C law i) sample input (L.jets q) (paid (.raw sign α)).2.1
  have base := mem_sourceAtoms C law i ha
  have result := derivativeRetainedLiftEvaluation_of_coverage (factorDatum C law i) J
    (derivative_cutoff C law i) (derivative_background C law i) (derivative_root C law i)
    le (L.evaluation q) (E q) old a coverage (L.domains q _ base) input (L.jets q)
    (paid a).2.1 (L.germs q _ base)
  exact ⟨result.1 fun _ _ _ _ => inside,result.2⟩

#print axioms continued_atom

end Hilbert16.CleanRoom.Calculation
