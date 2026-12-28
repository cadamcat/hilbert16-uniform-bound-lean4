import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # How finitely many packets on the context's frame are evaluated from the context

Either every packet has a full prepared evaluation map from the context, or the packets are packets
of a frame library over the context's packet data (the chart route: chart packets have their own
evaluations only on chart tests, so they enter through the library's base packets, and polynomials
of library packets carry no map from the context, `FramePolynomialPacket`).
Source: 04-calculus.tex:95–158,245–313; 11-counting.tex:838–871.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- **The source of finitely many packets on the context's frame.** `maps`: a full prepared
evaluation map from the context to each packet (`PreparedPacketEvaluationMap`). `library`: the
context's availability states lie at planned requests, and each packet is a packet of a frame library
over the context's packet data, given as its data (recipes and growth constants; the library's
growth constants read only the shape of a request by its fields `growthBound_sameShape` and
`contextGrowthBound_sameShape`).
Source: 03-separation.tex:93–103,149–204; 04-calculus.tex:95–158,245–313; 11-counting.tex:838–871. -/
inductive ContextPacketSource {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : PacketCore Tag F n b) (D : PacketData C) {s : ℕ} (Q : Fin s → PacketCore Tag F n b) :
    Type 1 where
  | maps (eval : ∀ j, PreparedPacketEvaluationMap C (Q j))
  | library
      (hstates : ∀ h, ∃ R₀ : PacketRequest m n k b,
        (D.availability.state h).request = (D.plan R₀).working)
      {β : Type} (Src : β → SeededFrameAtom C)
      (prepare : PacketRequest m n k b → PacketRequest m n k b)
      (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
      {ι : Type} (W : ι → FrameAtom C) (L : FrameLibraryData D Src prepare refines W)
      (index : Fin s → ι) (index_core : ∀ j, (W (index j)).core = Q j)

end Hilbert16.Blueprint
