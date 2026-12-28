import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Refinement of overlaid output demands -/

noncomputable section

namespace Hilbert16.Blueprint

open Set

/- Source: 04-calculus.tex:59–63,101–109,245–313.
Use the derivative inclusion from hSQ; all numerical fields are copied from Q.
Unpack Refines and copy the other fields as in the original overlay proof. -/
theorem PacketRequest.overlay_refines_right {m n k : ℕ} {b : Space n}
    {S Q : PacketRequest m n k b} (hSQ : S.Refines Q) :
    (S.overlay Q).Refines Q := by
  rcases hSQ with ⟨hl, _, hd, hu, _, _, ht, _, _, _, _, _, _, _⟩
  exact ⟨by simpa [PacketRequest.overlay] using hl,
    by simp [PacketRequest.overlay],
    by simpa [PacketRequest.overlay] using hd,
    by simpa [PacketRequest.overlay] using hu,
    le_rfl, fun _ => le_rfl,
    by simpa [PacketRequest.overlay] using ht,
    Subset.rfl, le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl,
    fun _ h => h⟩

end Hilbert16.Blueprint
