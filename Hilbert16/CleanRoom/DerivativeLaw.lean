import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.CleanRoom.DerivativeInterpolation
import Hilbert16.CleanRoom.DerivativeRule
import Hilbert16.CleanRoom.DerivativeStart
import Hilbert16.CleanRoom.DerivativeControlled
import Hilbert16.CleanRoom.DerivativeRebase
/-! # Independent differentiation on the calculated operand -/

noncomputable section

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.LocalElimination
open Hilbert16.InversePackets.DatumEstimates

open private sameCut_family from
  Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Derivative.MonotoneForwardAimed

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Calculation

variable (C : PacketCore T F n b) (law : ComplexDatumLaw C) (i : ComplexDerivativeSlot (n+k))

/-- The selected derivative inherits the complex continuation
of its operand. For lifts request both the original atoms and
all extra mixed factors before taking the sample points.
Source: `03-separation.tex:91–112,1211–1218`,
`04-calculus.tex:95–109,223–241,288–310,356–402,692–705`. -/
def derivativeContinuation : RoomComplexPathSupply (derivativeConstruction C law i).core
    (derivativeDatum C law i) where
  rooms := derivativeRooms C law i
  evaluations := derivativeAdmission C law i
  ready := derivativeReady C law i
  ready_exists := derivativeReady_exists C law i
  ready_enlarge _ _ _ := derivativeReady_enlarge C law i
  refines _ _ h := (derivativeReady_plan C law i h).1
  retained_joins _ _ h := (derivativeReady_plan C law i h).2.1
  buffer_requests _ _ h := (derivativeReady_plan C law i h).2.2.1
  safe_interval _ _ h := (derivativeReady_plan C law i h).2.2.2.1
  collar_window _ _ h := (derivativeReady_plan C law i h).2.2.2.2.1
  order _ _ h := (derivativeReady_plan C law i h).2.2.2.2.2.1
  planned _ _ h := (derivativeReady_plan C law i h).2.2.2.2.2.2
  controlled_response := derivative_controlled_response C law i
  lifts := by
    intro R Q h ι A E accepted covers rooms jets atoms order μ
    obtain ⟨original,evaluation,admitted,eq,paid⟩ := accepted
    subst A
    have baseRooms : (factorContinuation C law i).rooms.familyRoom
        (derivativeDemand C law i Q) ι original := by
      rw [← sameCut_family original]
      exact rooms
    have baseJets : OrdinaryTaylorControl original (operandPlan C law i Q).working.taylorOrder := by
      rw [← sameCut_family original]
      exact jets
    obtain ⟨cost,H,far,lift⟩ := (factorContinuation C law i).lifts _ _
      (derivativeReady_inputs C law i h) ι original evaluation admitted
      covers baseRooms baseJets (sourceAtoms C law i atoms) order μ
    refine ⟨cost,H,far,?_⟩
    intro points anchor sampled ready dom sample occurrences nonreal incident ordinary
    have old := fun q => sources_covered C law i (paid q) atoms (points q) (sample q)
    have readAt (q : ι) (a : PacketAtom C) (ha : a ∈ sourceAtoms C law i atoms) :
        a.OccursAt (original.test q) (points q) := by
      obtain ⟨target, ht, used⟩ := List.mem_flatMap.mp ha
      have occurrence := occurrences q target ht
      rcases List.mem_cons.mp used with rfl | extra
      · cases target <;>
          first | exact PacketTest.RawSampleOccurrence.of_weaken (derivative_inputs C law i Q) occurrence | trivial
      · cases target with
        | raw sign α =>
          change a ∈ derivativeAtoms C law i sign α at extra
          rw [derivativeAtoms] at extra
          rcases List.mem_append.mp extra with factors | band
          · obtain ⟨⟨node, exponent⟩, _, rfl⟩ := List.mem_map.mp factors
            have sourceOccurrence :=
              PacketTest.RawSampleOccurrence.of_weaken (derivative_inputs C law i Q) occurrence
            cases node <;> exact sourceOccurrence
          · exact bandAtoms_occursAt band _
        | _ => cases extra
    have bands (q : ι) : ∃ s j, points q ∈ ((original.test q).geometry.room s j).domain := by
      obtain ⟨s,j,hz⟩ := incident q
      exact ⟨s,j,(original.test q).weaken_domain_subset (derivative_inputs C law i Q) hz⟩
    obtain ⟨L,request,inside,used,held,zero,constraints⟩ :=
      lift points anchor sampled ready dom old readAt nonreal bands ordinary
    obtain ⟨B,req,inRoom,ok,prefixKept,_,agree⟩ :=
      derivative_interpolation C law i L held R request inside used E paid sample bands
    refine ⟨B,req,inRoom,ok,prefixKept,?_,?_⟩
    · intro q j src
      rw [(agree q).1,(agree q).2]
      exact zero q j src
    · intro q p M src
      rw [(agree q).1,(agree q).2]
      exact constraints q p M src

/-- All four complex test laws hold on the very derivative
selected for the finite arithmetic.
Source: `04-calculus.tex:185–205,223–241,356–402`. -/
theorem complexDerivative_law : ComplexDatumLaw (complexDerivative C law i) := by
  rw [(derivative_captured C law i).2]
  exact ⟨derivativeDatum C law i,⟨derivativeContinuation C law i⟩,
    derivativeDatum_starts C law i,derivativeDatum_rebase C law i,derivativeDatum_growth C law i⟩

theorem derivative_law (j : Fin (n+k)) : ComplexDatumLaw (derivative C law j) :=
  complexDerivative_law C law (j,false)

end Calculation

namespace StageHistory

variable {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}
  {Tag : Type} {M N K d : ℕ} {G : FlagSignature M K} {c : Space N}
  {Y : Fin (d + 1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core}
  (H : StageHistory source Y B)
  (f : PacketFormula (d + 1) N M K) (ok : (H.packet f).isSome)

end StageHistory
end Hilbert16.CleanRoom
