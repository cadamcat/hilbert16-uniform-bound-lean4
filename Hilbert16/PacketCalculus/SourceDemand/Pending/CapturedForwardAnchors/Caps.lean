import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
/-!
# Cap restriction keeps growth extensions

Replacing join caps by a constant, or by the minimum with a positive guard,
does not change labels, uses, transitions, words or the ordinary room.
Source: 04-calculus.tex:34–54,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint Set

/-- Unit caps are a growth extension of each other when the original requests are. -/
theorem uniformCaps_growthExtension {m n k : ℕ} {b : Space n}
    {L W : PacketRequest m n k b} (h : L.GrowthExtension W) (ε : ℝ) (hε : 0 < ε) :
    (withUniformCaps L ε hε).GrowthExtension (withUniformCaps W ε hε) := by
  rcases h with ⟨href, hjoins, hderiv, -, hnorm, hjet, htaylor, hback, hbuf, hsafe, hcol⟩
  rcases href with ⟨hl, hj, hd, hu, hw, -, ht, hn, hjetR, htaylorR, hb, hs, hg, hreq⟩
  exact ⟨⟨hl, hj, hd, hu, hw, fun _ => le_rfl, ht, hn, hjetR, htaylorR, hb, hs, hg, hreq⟩,
    hjoins, hderiv, rfl, hnorm, hjet, htaylor, hback, hbuf, hsafe, hcol⟩

/-- A request refines the same request with its caps replaced by a minimum. -/
theorem cap_refines_self {m n k : ℕ} {b : Space n}
    (W : PacketRequest m n k b) (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    W.Refines (restrictCaps W ε hε) := by
  exact ⟨Subset.rfl, Subset.rfl, Subset.rfl, fun _ h => h, le_rfl,
    fun j => min_le_right (ε j) (W.maximumJoinEpsilon j), fun _ h => h, Subset.rfl,
    le_rfl, le_rfl, le_rfl, Subset.rfl, Subset.rfl, fun _ h => h⟩

/-- The minimum with a fixed positive guard preserves a growth extension. -/
theorem cap_growthExtension {m n k : ℕ} {b : Space n}
    {L W : PacketRequest m n k b} (h : L.GrowthExtension W)
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    (restrictCaps L ε hε).GrowthExtension (restrictCaps W ε hε) := by
  rcases h with ⟨href, hjoins, hderiv, hεeq, hnorm, hjet, htaylor, hback, hbuf, hsafe, hcol⟩
  rcases href with ⟨hl, hj, hd, hu, hw, -, ht, hn, hjetR, htaylorR, hb, hs, hg, hreq⟩
  refine ⟨⟨hl, hj, hd, hu, hw, ?_, ht, hn, hjetR, htaylorR, hb, hs, hg, hreq⟩,
    hjoins, hderiv, ?_, hnorm, hjet, htaylor, hback, hbuf, hsafe, hcol⟩
  · intro j
    change min (ε j) (W.maximumJoinEpsilon j) ≤ min (ε j) (L.maximumJoinEpsilon j)
    rw [hεeq]
  · funext j
    change min (ε j) (W.maximumJoinEpsilon j) = min (ε j) (L.maximumJoinEpsilon j)
    rw [hεeq]

end Hilbert16.PacketCalculus.SourceDemand
