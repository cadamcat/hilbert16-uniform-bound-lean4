import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Transitivity of request refinement
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/- Proof sketch. Copy `availabilityRefinesTrans` (private, Blueprint/PacketData.lean): destructure both `Refines` conjunctions (13 components) and combine componentwise with `Finset.Subset.trans`, `le_trans`, list-membership composition and `Set.Subset.trans` (note the reversed directions for `maximumJoinEpsilon` and the ordinary rooms). -/
/-- Refinement of finite requests is transitive. -/
theorem packetRequest_refines_trans {m n k : ℕ} {b : Space n} {R O Q : PacketRequest m n k b}
    (hRO : R.Refines O) (hOQ : O.Refines Q) : R.Refines Q := by
  rcases hRO with ⟨hl, hj, hd, hu, hw, he, ht, hn, hjet, hTaylor, hb, hs, hg, hreq⟩
  rcases hOQ with ⟨hl', hj', hd', hu', hw', he', ht', hn', hjet', hTaylor', hb', hs', hg', hreq'⟩
  exact ⟨hl.trans hl', hj.trans hj', hd.trans hd', fun u h => hu' u (hu u h), hw.trans hw',
    fun j => (he' j).trans (he j), fun t h => ht' t (ht t h), hn.trans hn',
    hjet.trans hjet', hTaylor.trans hTaylor', hb.trans hb', hs'.trans hs, hg'.trans hg,
    fun U h => hreq' U (hreq U h)⟩

end Hilbert16.OneRateLayers
