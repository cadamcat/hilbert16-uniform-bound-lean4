import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.Tails
/-! # The requested tail request is monotone

Source: 04-calculus.tex:101–127.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/- Proof sketch. `tailRequested p π R` is `R` with the two root labels `(sign, ⟨p.castSucc, π⟩)` added
(Tails.lean:271–273). Unpack `h : L.Refines R` (PacketTests.lean:197–207, fourteen conjuncts); the labels
conjunct is `Finset.union_subset_union h.1 subset_rfl`, every other conjunct is the one of `h` (the other
fields are `L`'s and `R`'s). Source: 04-calculus.tex:101–127. -/
/-- The requested tail request is monotone in the request.
Source: 04-calculus.tex:101–127. -/
theorem tailRequested_mono (p : Fin m) (π : Space p.val) {L R : PacketRequest m n k b}
    (h : L.Refines R) : (tailRequested p π L).Refines (tailRequested p π R) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h
  exact ⟨Finset.union_subset_union h1 subset_rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14⟩

end Hilbert16.OwningSymbols
