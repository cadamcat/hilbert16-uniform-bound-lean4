import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeAdmission
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.RestrictedDifferentiatedBounds
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceIntersection
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.SourceResponseBounds
import Hilbert16.LocalElimination.TestLaws
/-! # Owning transitions after restriction to the derivative operands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  (R : PacketRequest m n k b)

abbrev derivativePlan := (derivativeDatum C law i).plan R

/-- Each parent of a planned transition is among the requested
main labels. Every child selected by that very truncation has a
use on the same fringe. Source: `03-separation.tex:132–147`,
`04-calculus.tex:95–109,128–133,356–402`. -/
theorem transition_domain
    {t : PacketTest F n b (derivativePlan C law i R).working}
    (E : PacketEvaluation (derivativeConstruction C law i).core t)
    (u : TransitionRequest m) (hu : u ∈ (derivativePlan C law i R).working.transitions)
    (s : Bool) (α : PacketLabel m)
    (ha : PacketAtom.raw s α ∈ (Hilbert16.Blueprint.PacketFormula.transition
      (C := (derivativeConstruction C law i).core) u.sign u.band u.prefixValues
      ((derivativePlan C law i R).truncation u hu).terms.toList).atoms) :
    ∀ z ∈ (t.geometry.room u.sign u.band).fringe,
      t.MainDemandAt (derivativePlan C law i R).working s α z := by
  rcases (derivativeResponse_raw_transition u.sign s u.band u.prefixValues α _).mp ha with
    ⟨rfl,rfl⟩ | ⟨a,mem,rfl,rfl⟩
  · have parent : (u.sign,⟨u.band.castSucc,u.prefixValues⟩) ∈
        (derivativePlan C law i R).working.labels :=
      (buildInitialSourcePlan (derivativeConstruction C law i).core R).parent_requested u hu
    exact fun _ hz => Or.inl ⟨_, _, rfl, parent, BandRoom.fringe_subset_belowSide _ hz⟩
  · have child := (derivativePlan C law i R).child_use u hu a (Finset.mem_toList.mp mem)
    exact fun _ hz => Or.inr ⟨_, child, rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), hz⟩

variable {ι : Type} (A : ControlledPacketTests F b (operandPlan C law i R).working ι)
  (E : ∀ a, PacketEvaluation (derivativeConstruction C law i).core
    ((A.test a).weaken (derivative_inputs C law i R)))
  (D : ∀ a, PacketEvaluation (derivativeConstruction C law i).core
    ((A.test a).weaken (derivative_inputs C law i R)))

/-- Keep the old jets but restrict the differentiated response
to the new common domains. Planned transition terms are enough
to transfer the full estimates.
Source: `04-calculus.tex:95–109,128–133,356–402,407–489`. -/
def restrictedBounds
    (same : ∀ a j s α, (E a).backgroundRawDomain j s α = (D a).backgroundRawDomain j s α)
    (B : DifferentiatedPacketBounds (A.weaken (derivative_inputs C law i R) rfl) E)
    (J : RateThreshold m)
    (listed : ∀ e ∈ J.comparisons, ∃ t ∈ A.threshold.comparisons, e.1 = t.1)
    (covered : ∀ a (z : ℂ), ((A.test a).weaken (derivative_inputs C law i R)).InWindow J z.re →
      ((A.test a).weaken (derivative_inputs C law i R)).CoverAt
        (D a).domain (D a).backgroundRawDomain z)
    (cuts : ∀ t ht, (B.transition t ht).truncation = (derivativePlan C law i R).truncation t ht) :
    DifferentiatedPacketBounds (A.weaken (derivative_inputs C law i R) rfl) (fun a =>
      derivativeSourceIntersection (derivativePlan C law i R).working.refines_refl (D a) (E a)) := by
  let refl := (derivativePlan C law i R).working.refines_refl
  refine derivativeSourceIntersection_bounds refl rfl
    (A.weaken (derivative_inputs C law i R) rfl) D E
    (fun a j s α => (same a j s α).subset) B J listed covered ?_
  intro u hu a s α mem
  rw [cuts u hu] at mem
  exact transition_domain C law i R (D a) u hu s α mem

#print axioms transition_domain
#print axioms restrictedBounds

end Hilbert16.CleanRoom.Calculation
