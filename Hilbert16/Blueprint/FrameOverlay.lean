import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Frame overlays of requests

The frame overlay of an output request `S` on a base request `Q` takes the finite demands of `S`
(labels, uses, transitions, words) and its normalizations, and every other numerical control and the
ordinary room of `Q`. It is the request of the frame library's joint estimates: a packet whose bounds
pay only the normalizations of its own planned request can estimate a family of a planned context
request `Q` weakened to the frame overlay, at `Q`'s Taylor order. `PacketRequest.overlay` itself keeps
`Q`'s normalizations (`PacketRequest.overlay_controls`).
Source: 03-separation.tex:149–204; 04-calculus.tex:59–63,95–127,245–313,407–452.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/-- The overlay of the finite demands and the normalizations of `S` on the other numerical controls
and the ordinary room of `Q`.
Source: 03-separation.tex:149–204; 04-calculus.tex:59–63,101–109,245–313,407–452. -/
def PacketRequest.frameOverlay {m n k : ℕ} {b : Space n}
    (S Q : PacketRequest m n k b) : PacketRequest m n k b :=
  { S.overlay Q with normalizations := S.normalizations }

/-- A request refining `Q` gives a frame overlay refining `Q` (a port of
`PacketRequest.overlay_refines_right`; the normalizations from `hSQ`).
Source: 04-calculus.tex:59–63,101–109,245–313. -/
theorem PacketRequest.frameOverlay_refines_right {m n k : ℕ} {b : Space n}
    {S Q : PacketRequest m n k b} (hSQ : S.Refines Q) :
    (S.frameOverlay Q).Refines Q := by
  rcases hSQ with ⟨hl, _, hd, hu, _, _, ht, hn, _, _, _, _, _⟩
  exact ⟨by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hl,
    by simp [PacketRequest.frameOverlay, PacketRequest.overlay],
    by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hd,
    by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hu,
    le_rfl, fun _ => le_rfl,
    by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using ht,
    by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hn,
    le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩

/-- Frame overlays are monotone in the output request (a port of
`PacketRequest.overlay_mono_left`; the normalizations from `h`).
Source: 04-calculus.tex:34–39,59–63. -/
theorem PacketRequest.frameOverlay_mono_left {m n k : ℕ} {b : Space n}
    {S S' : PacketRequest m n k b} (Q : PacketRequest m n k b) (h : S.Refines S') :
    (S.frameOverlay Q).Refines (S'.frameOverlay Q) := by
  rcases h with ⟨hl, _, hd, hu, _, _, ht, hn, _, _, _, _, _⟩
  exact ⟨by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hl,
    by simp [PacketRequest.frameOverlay, PacketRequest.overlay],
    by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hd,
    by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hu,
    le_rfl, fun _ => le_rfl,
    by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using ht,
    by simpa [PacketRequest.frameOverlay, PacketRequest.overlay] using hn,
    le_rfl, le_rfl, le_rfl,
    by intro x hx; exact hx,
    by intro x hx; exact hx, fun _ h => h⟩

end Hilbert16.Blueprint
