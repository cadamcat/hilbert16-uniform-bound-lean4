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
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.Retest.FormalArray
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- Preserve the two requirement clauses of the supplied fit. Every original
new-item domain embeds into the left summand of its decorated list.
Use that embedding in the final fit clause.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
/-- A fit of the decorated core supplies a fit of the original core. -/
theorem frameContextBaseGuardCore_forgetFit (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) (R R' : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (frameContextBaseGuardCore C X) R R') : OrdinaryRoomFits C R R' := by
  refine ⟨hfit.1, hfit.2.1, ?_⟩
  intro U hU
  apply hfit.2.2 U
  rcases hU with ⟨t, ht1, ht2, ht3⟩ | ⟨x, hx1, hx2, hx3⟩ | ⟨u, hu1, hu2, hu3⟩
  · exact Or.inl ⟨t, ht1, ht2, List.mem_append.mpr (Or.inl ht3)⟩
  · exact Or.inr (Or.inl ⟨x, hx1, hx2, List.mem_append.mpr (Or.inl hx3)⟩)
  · exact Or.inr (Or.inr ⟨u, hu1, hu2, List.mem_append.mpr (Or.inl hu3)⟩)

end Hilbert16.FramePolynomial
