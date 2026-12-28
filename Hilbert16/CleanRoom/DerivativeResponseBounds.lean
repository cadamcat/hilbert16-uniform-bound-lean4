import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeCommon
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.DerivativeRawBounds
import Hilbert16.CleanRoom.DerivativeTransitions
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.FactorRestriction
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneNextRequest
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotonePlan
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneResponse
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictedDifferentiatedBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictionFormulas
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.LocalElimination.TestLaws
/-! # Exact truncations after both derivative domain restrictions -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  (R : PacketRequest m n k b) {ι : Type}

/-- Each term of the calculated transition is already covered by
the original source. Parent labels and the source cuts for child
labels are taken from the same plan.
Source: `03-separation.tex:132–147`, `04-calculus.tex:95–109,128–133`. -/
theorem source_transition_domain {t : PacketTest F n b (operandPlan C law i R).working}
    (source : PacketEvaluation C t)
    (u : TransitionRequest m) (hu : u ∈ (derivativePlan C law i R).working.transitions)
    (s : Bool) (α : PacketLabel m)
    (ha : PacketAtom.raw s α ∈ (Hilbert16.Blueprint.PacketFormula.transition
      (C := (derivativeConstruction C law i).core) u.sign u.band u.prefixValues
      ((derivativePlan C law i R).truncation u hu).terms.toList).atoms) :
    ∀ z ∈ (t.geometry.room u.sign u.band).fringe,
      (t.weaken (derivative_inputs C law i R)).MainDemandAt (derivativePlan C law i R).working s α z := by
  intro z hz
  have fringe : z ∈ ((t.weaken (derivative_inputs C law i R)).geometry.room u.sign u.band).fringe := by
    rwa [t.weaken_room_of_backstep (derivative_inputs C law i R) rfl]
  rcases (derivativeResponse_raw_transition u.sign s u.band u.prefixValues α _).mp ha with
    ⟨rfl,rfl⟩ | ⟨a,mem,rfl,rfl⟩
  · have parent : (u.sign,⟨u.band.castSucc,u.prefixValues⟩) ∈
        (derivativePlan C law i R).working.labels :=
      (buildInitialSourcePlan (derivativeConstruction C law i).core R).parent_requested u hu
    exact Or.inl ⟨_, _, rfl, parent, BandRoom.fringe_subset_belowSide _ fringe⟩
  · have child := (derivativePlan C law i R).child_use u hu a (Finset.mem_toList.mp mem)
    exact Or.inr ⟨_, child, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), fringe⟩

variable {A : ControlledPacketTests F b (operandPlan C law i R).working ι}
  {seed : ∀ q, PacketFlagEvaluation C (A.test q)} (response : FlagPacketResponse A seed)

/-- First retain the source domains and then intersect with the
domains of the actual factors. Both lists of truncations remain
unchanged. Source: `04-calculus.tex:95–109,245–268,356–402`. -/
theorem response_bounds (cuts : PlannedCuts (operandPlan C law i R) response)
    (growth : HasSourceGrowth C law i R response) :
    ∃ B : DifferentiatedPacketBounds (response.family.weaken (derivative_inputs C law i R) rfl)
        (fun q => responseEvaluation C law i R (response.evaluation q)),
      (∀ t ht, (B.transition t ht).truncation = (derivativePlan C law i R).truncation t ht) ∧
      ∀ l s j t ht matchAt, (B.background_transition l s j t ht matchAt).truncation =
        (derivativePlan C law i R).backgroundTruncation l s j t ht matchAt := by
  obtain ⟨B,main,background⟩ := derivativeEvaluation_bounds C law i R response cuts growth
  let input := derivative_inputs C law i R
  let mapped := fun q => derivativeEvaluation C law i R (response.evaluation q)
  let common := fun q => commonDerivative C law i R (response.evaluation q)
  let paid := fun q => paidEvaluation C law i R (response.evaluation q) (common q)
  have old : ∀ q l s α, (mapped q).backgroundRawDomain l s α ⊆
      (response.evaluation q).backgroundRawDomain l s α := by
    intro q l s α
    let h := derivativeMonotoneForward_refines (factorDatum C law i)
      (derivativeConstruction C law i) R
    exact (derivative_background C law i _ _ h (response.family.test q)
      (response.evaluation q) l s α).subset
  let first := derivativeSourceIntersection_bounds input rfl response.family
    response.evaluation mapped old B response.bounds.threshold
    response.bounds.threshold_expressions response.bounds.coverage (by
      intro t ht q s α mem
      rw [main t ht] at mem
      exact source_transition_domain C law i R (response.evaluation q) t ht s α mem)
  let finalBounds := restrictedBounds C law i R response.family
    common paid (fun _ _ _ _ => rfl) first first.threshold first.threshold_expressions (by
      intro q z time
      have inside := response.bounds.coverage q z
        (intersectionSourceWindow (T := response.family.test q) input
          (H := B.threshold) (J := response.bounds.threshold) time)
      exact restrictFactors_coverAt law i input (response.evaluation q) (common q)
        (derivative_paid C law i R) (control_demand C law i R).1
        (control_demand C law i R).2.2.2.1 inside (first.coverage q z time)) main
  exact ⟨finalBounds,main,background⟩

#print axioms response_bounds

end Hilbert16.CleanRoom.Calculation
