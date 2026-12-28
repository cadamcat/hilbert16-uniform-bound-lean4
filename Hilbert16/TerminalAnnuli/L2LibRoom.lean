import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedExistence
import Hilbert16.TerminalAnnuli.MixedKernel
/-!
# Library rooms with prescribed radii below the library caps

A room for the main (library) kernel is obtained below any prescribed
input radius, parameter slack and maximal slope, cut against the fixed
library caps so the retestable library is available. Only the frozen
library family enters, as a named input.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Rooms with prescribed radii carry the retestable library. -/
theorem library_room_exists (S : MixedSpec) (hdamp : S.damped = false)
    (i p m : ℝ) (hi : 0 < i) (hiR : i < S.stateRadius)
    (hp : 0 < p) (hpR : p < S.parameterRadius) (hm : S.slopeLimit + 1 < m) :
    ∃ M : MixedRoom S, M.inRad ≤ i ∧ M.pSlack ≤ p ∧ M.maxSlope = m ∧
      Nonempty (RetestablePrimitiveLibrary (.mixed S (M.certificate hdamp))) := by
  obtain ⟨aB, iB, pB, haB, hiB, hpB, hlib⟩ := mixed_room_library S hdamp
  set i' : ℝ := min i iB with hi'
  set p' : ℝ := min p pB with hp'
  have hi'pos : 0 < i' := lt_min hi hiB
  have hp'pos : 0 < p' := lt_min hp hpB
  have hi'R : i' < S.stateRadius := lt_of_le_of_lt (min_le_left _ _) hiR
  have hp'R : p' < S.parameterRadius := lt_of_le_of_lt (min_le_left _ _) hpR
  obtain ⟨M, hamp, hin, hpslack, hmax⟩ := MixedRoom.exists_le S aB i' p' m haB
    hi'pos hi'R hp'pos hp'R hm
  refine ⟨M, ?_, ?_, hmax, ?_⟩
  · rw [hin]; exact min_le_left _ _
  · rw [hpslack]; exact min_le_left _ _
  · exact hlib M hamp (hin.symm ▸ min_le_right _ _) (hpslack.symm ▸ min_le_right _ _)

#print axioms library_room_exists

end Hilbert16.TerminalAnnuli
