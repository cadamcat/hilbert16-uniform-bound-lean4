import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Continuation
/-!
# The continuable states are closed under continuation
-/

noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/- Proof sketch. Unfold `ContinuationClosed` and `Continuable`. Given `s` with a
closed class `G ∋ s`, a later request `R'` and `hr`, apply the closedness of `G`
to get `s'` with `G s'` and `PathContinuation s R' s'`; the same `G` witnesses
`Continuable C s'`. -/
/-- The continuable states form a class closed under continuation. -/
theorem continuable_closed {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) : ContinuationClosed C (Continuable C) := by
  intro s hs R' hR'
  rcases hs with ⟨G, hGclosed, hsG⟩
  obtain ⟨s', hs'G, hcontinuation⟩ := hGclosed s hsG R' hR'
  exact ⟨s', ⟨G, hGclosed, hs'G⟩, hcontinuation⟩

end Hilbert16.OneRateLayers.PathSupply
