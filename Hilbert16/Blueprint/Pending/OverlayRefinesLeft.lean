import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Refinement of overlaid output demands -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/- Source: 04-calculus.tex:59–63,101–109,245–313.
Use the derivative inclusion from hRS, and all numerical/room inclusions from hRS.trans hSQ.
Unpack Refines and copy the other fields as in the original overlay proof. -/
theorem PacketRequest.overlay_refines_left {m n k : ℕ} {b : Space n}
    {R S Q : PacketRequest m n k b}
    (hRS : R.Refines S) (hSQ : S.Refines Q) :
    R.Refines (S.overlay Q) := by
  have hRQ : R.Refines Q := hRS.trans hSQ
  rcases hRS with
    ⟨hlabels, _, hderivatives, huses, _, _, htransitions, _, _, _, _, _, _, _⟩
  rcases hRQ with
    ⟨_, hjoins, _, _, hsideWeight, hjoinEpsilon, _, hnormalizations,
      hjetOrder, htaylorOrder, hbackstep, hsmaller, hlarger, hreq⟩
  exact ⟨hlabels, hjoins, hderivatives, huses, hsideWeight, hjoinEpsilon,
    htransitions, hnormalizations, hjetOrder, htaylorOrder, hbackstep, hsmaller,
    hlarger, hreq⟩

end Hilbert16.Blueprint
