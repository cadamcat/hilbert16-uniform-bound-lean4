import Hilbert16.CleanRoom.DerivativeAdmission
import Hilbert16.CleanRoom.DerivativeTransitions
/-! # The finite source test after cutting the actual derivative domain -/

noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))
  (R : PacketRequest m n k b) {t : PacketTest F n b (operandPlan C law i R).working}
  (source : PacketEvaluation C t)
  (E : PacketEvaluation (derivativeConstruction C law i).core
    (t.weaken (derivative_inputs C law i R)))

theorem paidDomain (a : PacketAtom (derivativeConstruction C law i).core) :
    a.domain (paidEvaluation C law i R source E) ⊆ a.domain E := by
  cases a with
  | raw => exact inter_subset_left
  | _ => exact Subset.rfl

theorem paidSample (a : PacketAtom (derivativeConstruction C law i).core)
    {z : ℂ} (sample : z ∈ a.domain E)
    (operands : ∀ v ∈ extraAtoms C law i a, z ∈ v.domain source) :
    z ∈ a.domain (paidEvaluation C law i R source E) := by
  cases a with
  | raw => exact ⟨sample,operands⟩
  | _ => exact sample

/-- The factor list is fixed independently of future samples.
This admission keeps the comparison with the full source for
every atom of the derivative simultaneously.
Source: `04-calculus.tex:95–109,223–241,356–402`. -/
theorem paidEvaluation_agrees
    (compare : ∀ a : PacketAtom (derivativeConstruction C law i).core,
      let u := derivativeSourceAtom (derivativeConstruction C law i) a
      a.domain E ⊆ u.domain source ∧ (a.evaluation E).lift = (u.evaluation source).lift) :
    paidAt C law i source (paidEvaluation C law i R source E) := by
  intro a
  refine ⟨(paidDomain C law i R source E a).trans (compare a).1,?_,?_⟩
  · exact (restrictFactors_lift law i (derivative_inputs C law i R) source E
      (derivative_paid C law i R) (control_demand C law i R).1
      (control_demand C law i R).2.2.2.1 a).trans (compare a).2
  · intro v hv z sample
    cases a with
    | raw s α => exact paidEvaluation_samples C law i R source E s α sample v hv
    | _ => contradiction

def intersectedEvaluation :=
  derivativeSourceIntersection (derivativePlan C law i R).working.refines_refl
    (paidEvaluation C law i R source E) E

theorem intersected_agrees
    (compare : ∀ a : PacketAtom (derivativeConstruction C law i).core,
      let u := derivativeSourceAtom (derivativeConstruction C law i) a
      a.domain E ⊆ u.domain source ∧ (a.evaluation E).lift = (u.evaluation source).lift) :
    paidAt C law i source (intersectedEvaluation C law i R source E) := by
  have original := paidEvaluation_agrees C law i R source E compare
  intro a
  have domain : a.domain (intersectedEvaluation C law i R source E) ⊆
      a.domain (paidEvaluation C law i R source E) := by
    cases a with
    | raw | backgroundRaw => exact inter_subset_right
    | _ => exact Subset.rfl
  exact ⟨domain.trans (original a).1, (derivativeSourceIntersection_atom_lift
    (derivativePlan C law i R).working.refines_refl (paidEvaluation C law i R source E) E a).trans
      (compare a).2, fun v hv => domain.trans ((original a).2.2 v hv)⟩

end Hilbert16.CleanRoom.Calculation
