import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Presentations
import Hilbert16.Challenge
import Hilbert16.TerminalAnnuli.L2CellSpec
import Hilbert16.TerminalAnnuli.L2SpecData
/-!
# From covering letter lists to terminal catalogs

A list of terminal letters covering every scalar subarc yields a terminal
piece catalog. Lists (not finsets) avoid any decidability hypothesis on
letters; grids stay finsets until mapped to letters.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}

/-- A covering letter list gives a terminal piece catalog. -/
theorem catalog_of_covering (letters : List TerminalLetter)
    (cover : ∀ V curve start finish, ScalarSubarc P V curve start finish →
      ∃ L ∈ letters, Nonempty (TerminalSubarc L V curve start finish)) :
    Nonempty (TerminalPieceCatalog P) := by
  refine ⟨⟨letters.length, fun j => letters.get j, ?_⟩⟩
  intro V curve start finish h
  obtain ⟨L, hLmem, hrep⟩ := cover V curve start finish h
  rw [List.mem_iff_getElem] at hLmem
  obtain ⟨n, hn, heq⟩ := hLmem
  refine ⟨⟨n, hn⟩, ?_⟩
  rw [List.get_eq_getElem, heq]
  exact hrep

#print axioms catalog_of_covering

end Hilbert16.TerminalAnnuli
