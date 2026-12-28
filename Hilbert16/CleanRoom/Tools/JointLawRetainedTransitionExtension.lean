import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Later extensions of a restricted transition inventory -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- Read the native later request with the stored native transitions still
available. Those terms need not occur in the visible inventory.
Source: 03-separation.tex:191–205,1107–1115,1211–1218;
04-calculus.tex:34–42. -/
def restorePreparedTransitions (native request : PacketRequest m n k b) : PacketRequest m n k b :=
  { request with transitions := request.transitions ++ native.transitions }

/-- A valid request on the visible transitions gives a valid later request
on the stored path after restoring its native transition list. Earlier
joins keep their native budgets exactly. Source: 03-separation.tex:191–205,
1107–1115,1211–1218; 04-calculus.tex:34–42. -/
theorem restorePreparedTransitions_later {native request : PacketRequest m n k b}
    {ts : List (TransitionRequest m)} (paid : ∀ t ∈ ts, t ∈ native.transitions)
    (later : LaterRequestExtension { native with transitions := ts } request) :
    LaterRequestExtension native (restorePreparedTransitions native request) := by
  obtain ⟨⟨labels, joins, words, uses, side, epsilon, _, norms, jets, taylor, backstep,
    small, large, domain⟩, precision, buffers, safe, collar, normalizes, exactEarlier⟩ := later
  refine ⟨⟨labels, joins, words, uses, side, epsilon, fun _ h => List.mem_append_right _ h,
    norms, jets, taylor, backstep, small, large, domain⟩, precision, buffers, safe, collar,
    normalizes, ?_⟩
  intro t present held
  rcases List.mem_append.mp present with asked | old
  · exact paid t (exactEarlier t asked held)
  · exact old

#print axioms restorePreparedTransitions_later

end Hilbert16.CleanRoom.JointGrowth
