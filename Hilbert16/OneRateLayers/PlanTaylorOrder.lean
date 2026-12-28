import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Reserving a finite Taylor order in a packet plan

Source: `03-separation.tex:91–112`; `04-calculus.tex:46–77`.
-/

noncomputable section

namespace Hilbert16.OneRateLayers

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Raise the working Taylor order to at least `q`, retaining all chosen
comparisons, truncations, child uses, labels, rooms and other controls.
See 03-separation.tex:91–112 and 04-calculus.tex:34–39,46–57,73–77. -/
def raisePlanTaylorOrder {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    (P : PlannedPacketRequest C R) (q : ℕ) : PlannedPacketRequest C R :=
  { working := { P.working with taylorOrder := max P.working.taylorOrder q }
    refines := by
      rcases P.refines with ⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm,
        hjet, htaylor, hback, hsmall, hlarge⟩
      exact ⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet,
        le_max_of_le_left htaylor, hback, hsmall, hlarge⟩
    comparisons := P.comparisons
    comparisons_clockFree := P.comparisons_clockFree
    buffer_requests := P.buffer_requests
    safe_interval := P.safe_interval
    collar_window := P.collar_window
    truncation := P.truncation
    child_use := P.child_use
    backgroundTruncation := P.backgroundTruncation
    background_child_use := P.background_child_use
    truncation_terms := P.truncation_terms
    backgroundTruncation_terms := P.backgroundTruncation_terms }

theorem raisePlanTaylorOrder_taylorOrder {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (P : PlannedPacketRequest C R) (q : ℕ) :
    q ≤ (raisePlanTaylorOrder P q).working.taylorOrder :=
  le_max_right _ _

theorem raisePlanTaylorOrder_working {C : PacketCore Tag F n b}
    {R : PacketRequest m n k b} (P : PlannedPacketRequest C R) (q : ℕ) :
    (raisePlanTaylorOrder P q).working =
      { P.working with taylorOrder := max P.working.taylorOrder q } := rfl

/-- A later extension remains a later extension after its Taylor order is raised. -/
theorem raisePlanTaylorOrder_later {C : PacketCore Tag F n b}
    {R O : PacketRequest m n k b} (P : PlannedPacketRequest C R) (q : ℕ)
    (h : LaterRequestExtension O P.working) :
    LaterRequestExtension O (raisePlanTaylorOrder P q).working := by
  rcases h with ⟨⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet,
    htaylor, hback, hsmall, hlarge⟩, hepsilon, hbuffer, hsafe, hcollar, hnormal⟩
  exact ⟨⟨hlabels, hjoins, hder, huse, hside, heps, htrans, hnorm, hjet,
    le_max_of_le_left htaylor, hback, hsmall, hlarge⟩,
    hepsilon, hbuffer, hsafe, hcollar, hnormal⟩

end Hilbert16.OneRateLayers
