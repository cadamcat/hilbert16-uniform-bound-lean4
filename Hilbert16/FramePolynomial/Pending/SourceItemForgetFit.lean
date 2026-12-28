import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/- Preserve the terminal-coefficient and explicit-requirement fit clauses.
Each original item domain belongs to the left summand of the completed
list. Apply the new-item fit to that domain and the same pair of requests.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
/-- A fit of the source-completed core supplies a fit of the original core. -/
theorem frameSourceItemCore_forgetFit (C : PacketCore Tag F n b)
    (R R' : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (frameSourceItemCore C) R R') :
    OrdinaryRoomFits C R R' := by
  rcases hfit with ⟨hcoeff, hreq, hitem⟩
  refine ⟨?_, hreq, ?_⟩
  · intro sign α h hnew
    exact hcoeff sign α h hnew
  · intro U hU
    apply hitem U
    rcases hU with ⟨t, ht, hnot, hmem⟩ | ⟨x, hx, hnot, hmem⟩ | ⟨u, hu, hnot, hmem⟩
    · exact Or.inl ⟨t, ht, hnot, List.mem_append.mpr (Or.inl hmem)⟩
    · exact Or.inr (Or.inl ⟨x, hx, hnot, List.mem_append_left _ hmem⟩)
    · exact Or.inr (Or.inr ⟨u, hu, hnot, List.mem_append.mpr (Or.inl hmem)⟩)

end Hilbert16.FramePolynomial
