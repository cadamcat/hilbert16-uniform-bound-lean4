import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedInitialReserveClass
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
/-! # Finite demands on already selected joins -/

set_option autoImplicit false

namespace Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- An angular restriction keeps the words, items, and entering
prefixes at the same joins. Source: `03-separation.tex:132–147,191–205`. -/
theorem HeldDemandsKept.withItems {R Q : PacketRequest m n k b} (controls : PacketRequest m n k b)
    (kept : HeldDemandsKept R Q) : HeldDemandsKept R (controls.withItems Q) :=
  ⟨kept.words, ⟨kept.items.labels, kept.items.uses, kept.items.normalizations, kept.items.transitions,
    kept.items.earlierTransitions⟩, fun j hj => kept.entries j hj⟩

#print axioms HeldDemandsKept.withItems

end Hilbert16.Blueprint
