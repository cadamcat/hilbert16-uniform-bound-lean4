import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.DerivativeConstruction
import Hilbert16.CleanRoom.FactorAtoms
import Hilbert16.CleanRoom.FactorDatum
import Hilbert16.CleanRoom.FactorPayment
import Hilbert16.CleanRoom.Operations
import Hilbert16.IndependentDerivatives.Construction
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.CutoffSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
/-! # The single source evaluation used by every derivative sample -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Calculation

open Set Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

def extraAtoms : PacketAtom (derivativeConstruction C law i).core → List (PacketAtom C)
  | .raw sign α => derivativeAtoms C law i sign α
  | _ => []

/-- Choose all required representative comparisons before the
points on the controlled family. Source: `04-calculus.tex:95–109,
223–241,356–402,692–705`. -/
def sourceAtoms (atoms : List (PacketAtom (derivativeConstruction C law i).core)) :
    List (PacketAtom C) :=
  atoms.flatMap fun a => derivativeSourceAtom (derivativeConstruction C law i) a ::
    extraAtoms C law i a

theorem mem_sourceAtoms {atoms : List (PacketAtom (derivativeConstruction C law i).core)}
    {a : PacketAtom (derivativeConstruction C law i).core} (ha : a ∈ atoms) :
    derivativeSourceAtom (derivativeConstruction C law i) a ∈ sourceAtoms C law i atoms :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_cons_self ..⟩

theorem mem_extraAtoms {atoms : List (PacketAtom (derivativeConstruction C law i).core)}
    {a : PacketAtom (derivativeConstruction C law i).core} (ha : a ∈ atoms)
    (v : PacketAtom C) (hv : v ∈ extraAtoms C law i a) :
    v ∈ sourceAtoms C law i atoms :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_cons_of_mem _ hv⟩

/-- The same evaluation pays the original atoms and all extra
factors. No new sample is compared to a different continuation.
Source: `04-calculus.tex:95–109,223–241,245–268,356–402`. -/
def paidAt {R W : PacketRequest m n k b} {t : PacketTest F n b R} {u : PacketTest F n b W}
    (source : PacketEvaluation C t)
    (old : PacketEvaluation (derivativeConstruction C law i).core u) : Prop :=
  ∀ a : PacketAtom (derivativeConstruction C law i).core,
    let base := derivativeSourceAtom (derivativeConstruction C law i) a
    a.domain old ⊆ base.domain source ∧
    (a.evaluation old).lift = (base.evaluation source).lift ∧
    ∀ v ∈ extraAtoms C law i a, a.domain old ⊆ v.domain source

theorem sources_covered {R W : PacketRequest m n k b}
    {t : PacketTest F n b R} {u : PacketTest F n b W}
    {source : PacketEvaluation C t} {old : PacketEvaluation (derivativeConstruction C law i).core u}
    (paid : paidAt C law i source old)
    (atoms : List (PacketAtom (derivativeConstruction C law i).core))
    (z : ℂ) (inside : ∀ a ∈ atoms, z ∈ a.domain old) :
    ∀ v ∈ sourceAtoms C law i atoms, z ∈ v.domain source := by
  intro v hv
  obtain ⟨a,ha,eq⟩ := List.mem_flatMap.mp hv
  rcases List.mem_cons.mp eq with rfl | extra
  · exact (paid a).1 (inside a ha)
  · exact (paid a).2.2 v extra (inside a ha)

def derivativeAdmission : DatumEvaluationRooms (derivativeConstruction C law i).core
    (derivativeDatum C law i) where
  accepts R ι A E :=
    ∃ (tests : ControlledPacketTests F b (operandPlan C law i R).working ι)
      (source : ∀ a, PacketEvaluation C (tests.test a)),
      (factorEvaluations C law i).accepts (derivativeDemand C law i R) ι tests source ∧
      A = tests.weaken (derivative_inputs C law i R) rfl ∧
      ∀ a, paidAt C law i (source a) (E a)

#print axioms derivativeAdmission
#print axioms sources_covered

end Hilbert16.CleanRoom.Calculation
