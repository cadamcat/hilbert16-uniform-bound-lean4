import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Overlays are monotone in their finite demands

Source: 04-calculus.tex:34–39,59–63.
-/

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. `S.overlay Q` takes the labels, domain uses, transitions and derivative words of `S` and every other
field of `Q` (OverlayRequests.lean:55–62). Unpack `h : S.Refines S'` (PacketTests.lean:190–199, thirteen conjuncts)
and take its labels, derivatives, uses and transitions conjuncts; every other conjunct compares a field of `Q` with
itself (`subset_rfl`, `le_rfl`, `fun _ => le_rfl`), as in `PacketRequest.overlay_refines_right`
(Pending/OverlayRefinesRight.lean). Source: 04-calculus.tex:34–39,59–63. -/
/-- Overlaying the finite demands of a smaller request on `Q` gives a request refined by the overlay of a larger one.
Source: 04-calculus.tex:34–39,59–63. -/
theorem PacketRequest.overlay_mono_left {m n k : ℕ} {b : Space n}
    {S S' : PacketRequest m n k b} (Q : PacketRequest m n k b) (h : S.Refines S') :
    (S.overlay Q).Refines (S'.overlay Q) := by
  rcases h with ⟨hl, _, hd, hu, _, _, ht, _, _, _, _, _, _⟩
  exact ⟨by simpa [PacketRequest.overlay] using hl,
    by simp [PacketRequest.overlay],
    by simpa [PacketRequest.overlay] using hd,
    by simpa [PacketRequest.overlay] using hu,
    le_rfl, fun _ => le_rfl,
    by simpa [PacketRequest.overlay] using ht,
    by intro x hx; exact hx,
    le_rfl, le_rfl, le_rfl,
    by intro x hx; exact hx,
    by intro x hx; exact hx, fun _ h => h⟩

end Hilbert16.Blueprint
