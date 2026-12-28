import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
/-! # Ordinary fits under target request refinement

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127.
-/

set_option autoImplicit false
namespace Hilbert16.RawPackets.AtomicResidualPacketData
open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A room fitting the larger target also fits a smaller target. The old
request and its ordinary room are retained, including its old requirements.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–127. -/
theorem ordinaryRoomFits_target_of_refines (C : PacketCore Tag F n b)
    {R L J : PacketRequest m n k b} (hLJ : L.Refines J)
    (hfit : OrdinaryRoomFits C R J) : OrdinaryRoomFits C R L := by
  rcases hLJ with ⟨hlabels, _, _, huses, _, _, htransitions, _, _, _, _, _, _, hrequirements⟩
  refine ⟨?_, ?_, ?_⟩
  · intro sign α hα hnew
    apply hfit.1 sign α hα
    rcases hnew with ⟨hx, hn⟩ | ⟨u, hu, hn, hs, hl⟩ | ⟨t, ht, hn, a, ha, hc⟩
    · exact Or.inl ⟨hlabels hx, hn⟩
    · exact Or.inr (Or.inl ⟨u, huses u hu, hn, hs, hl⟩)
    · exact Or.inr (Or.inr ⟨t, htransitions t ht, hn, a, ha, hc⟩)
  · intro U hU hn
    exact hfit.2.1 U (hrequirements U hU) hn
  · intro U hnew
    apply hfit.2.2 U
    rcases hnew with ⟨t, ht, hn, hU⟩ | ⟨x, hx, hn, hU⟩ | ⟨u, hu, hn, hU⟩
    · exact Or.inl ⟨t, htransitions t ht, hn, hU⟩
    · exact Or.inr (Or.inl ⟨x, hlabels hx, hn, hU⟩)
    · exact Or.inr (Or.inr ⟨u, huses u hu, hn, hU⟩)

end Hilbert16.RawPackets.AtomicResidualPacketData
