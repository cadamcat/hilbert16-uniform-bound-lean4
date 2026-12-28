import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FactorPositions
import Hilbert16.CleanRoom.Factors
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.LowerRecord
import Hilbert16.CleanRoom.ModerateOutput
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SelectedWidthLimit
import Hilbert16.CleanRoom.StructuralList
/-! # The width used for the common domains

The transverse scale is a fixed positive integer power of
the prescribed width, also on the ambient clock. Multiplying
a divisor exponent by this integer gives its estimate in the
base width at the same final point.
Source: `05-elimination.tex:403–435,439–450,970–982`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.LiftRequest

open Filter Set
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I Y J D E : Endpoint source}
  {C : Segment Y J D} {L : Layout C e r} {V : Segment X I E}
  (R : LiftRequest X I L)

theorem transverse_power (i : ℕ) :
    R.ambientReferenceTransverse i = R.ambientReferenceWidth i ^ R.mode.power := by
  unfold ambientReferenceTransverse ambientReferenceWidth onClock
  split
  · rfl
  · exact (zero_pow R.power_pos.ne').symm

theorem moderateOutput.in_width (paid : moderateOutput V R.ambientReferenceTransverse) :
    moderateOutput V R.ambientReferenceWidth := by
  apply (V.chargesAtHits_iff _).mp
  intro γ member
  obtain ⟨B, test⟩ := (V.chargesAtHits_iff _).mpr paid γ member
  refine ⟨R.mode.power * B, ?_⟩
  filter_upwards [test] with i hi
  simp only [Segment.hitScale, Function.comp_apply, transverse_power, pow_mul] at hi ⊢
  exact hi

#print axioms transverse_power
#print axioms moderateOutput.in_width

end Hilbert16.CleanRoom.LiftRequest
