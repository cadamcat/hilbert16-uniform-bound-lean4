import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceDemand.CanonicalRequests
namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

/-
Destructure h and copy every component except the cap inequality.
For that component use min_le_min_left with h's cap inequality.
No room or domain requirement changes in either restriction.
Source: 04-calculus.tex:34–54,288–310.
-/
theorem restrictCaps_refines {m n k : ℕ} {b : Space n}
    {L W : PacketRequest m n k b} (h : L.Refines W)
    (ε : Fin m → ℝ) (hε : ∀ j, 0 < ε j) :
    (restrictCaps L ε hε).Refines (restrictCaps W ε hε) := by
  rcases h with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hr⟩
  exact ⟨hl, hj, hd, hu, hw, fun j => min_le_min_left (ε j) (he j), ht, hn, hjet, hTaylor, hb,
    hs, hg, hr⟩

end Hilbert16.PacketCalculus.SourceDemand
