import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.TerminalAnnuli.MixedAdmitted
import Hilbert16.TerminalAnnuli.MixedExistence
/-!
# Big trim rooms covering prescribed data

Trim passages carry untrimmed `O(ε)` amplitudes, so their rooms need
amplitude from below, not just from above. The squeezed-room construction
with upper cap `2b` gives `b ≤ amp` with exact radii.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

/-- Trim rooms covering a prescribed positive data bound. -/
theorem bigtrim_room_exists (S : MixedSpec) (b i p m : ℝ) (hb : 0 < b)
    (hb2 : b ≤ S.profileRadius / 4)
    (hb3 : b ≤ ((S.stateRadius - i) / 4) /
      ((2 * S.field.bound / S.profileRadius *
        ((S.left.fast.card + S.right.fast.card) * (2 / S.fastLower))) + 1))
    (hi : 0 < i) (hiR : i < S.stateRadius) (hp : 0 < p)
    (hpR : p < S.parameterRadius) (hm : S.slopeLimit + 1 < m) :
    ∃ M : MixedRoom S, b ≤ M.amp ∧ M.inRad = i ∧ M.pSlack = p ∧ M.maxSlope = m := by
  obtain ⟨M, hlo, _, hin, hpslack, hmax⟩ := MixedRoom.exists_amp_between S (2 * b) b i p m
    (by linarith) hb (by linarith) hb2 hb3 hi hiR hp hpR hm
  exact ⟨M, hlo, hin, hpslack, hmax⟩

#print axioms bigtrim_room_exists

end Hilbert16.TerminalAnnuli
