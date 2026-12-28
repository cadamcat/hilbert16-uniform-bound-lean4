import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Planned background truncation terms are source truncation terms -/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Every term of a planned background truncation is a term of the source
truncation at the same budget when the planned cutoff stays below
`max 0 budget + 1`, the cutoff of `sourcePrefixTruncation`: such a term is a child
below that cutoff.
Source: 03-separation.tex:132–147; 04-calculus.tex:141–158. -/
theorem plannedBackgroundTerm_mem_source {C : PacketCore Tag F n b}
    {W : PacketRequest m n k b} (P : PlannedPacketRequest C W) (l : Fin m) (sign : Bool)
    (j : Fin m) (t : TransitionRequest m) (ht : t ∈ P.working.transitions)
    (matchAt : t.Matches sign j 0)
    (hcap : ∀ a ∈ (P.backgroundTruncation l sign j t ht matchAt).terms,
      a < max 0 t.budget + 1) {a : ℝ}
    (ha : a ∈ (P.backgroundTruncation l sign j t ht matchAt).terms) :
    a ∈ (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).terms := by
  have hchild := ((P.backgroundTruncation l sign j t ht matchAt).exact_terms a).mp ha
  have hlt := hcap a ha
  exact (sourcePrefixTruncation (C.backgroundAtlas l).tree sign j 0 t.budget).exact_terms a |>.mpr
    ⟨hchild.1, hlt⟩

end Hilbert16.OrdinaryPacketPackages
