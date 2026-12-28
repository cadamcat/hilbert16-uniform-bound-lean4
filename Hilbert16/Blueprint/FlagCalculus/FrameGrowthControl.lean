import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # Growth constants that read only the shape of a request

Label growth reads only the labels, words and background uses of a request, not its numerical
controls (`PacketLabelGrowth`). A map's growth constant and a frame library's growth constants are
functions of the whole request. When a library packet is moved through a map, the map is evaluated at
a request whose controls are those of the map's preparation, while the library asks for growth at
requests with the controls of the overlay. These predicates say that the constants and the map's
preparation see only the labels, uses, transitions and words.
Source: 03-separation.tex:93–103,149–172; 04-calculus.tex:245–313. -/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-! `PacketRequest.SameGrowthShape` is defined in Blueprint/RequestShape.lean (imported by PreparedEvaluations.lean,
whose map record has the field `growthControlInvariant`). The predicates below are the fields `growthControlInvariant` of
`PreparedPacketEvaluationMap` and `growthBound_sameShape` / `contextGrowthBound_sameShape` of
`FrameLibraryData`, stated as propositions. -/

/-- A map whose growth constant and preparation read only the shape of the request: at requests
of the same shape it has the same growth constants, and its preparations have the same shape.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
def PreparedPacketEvaluationMap.GrowthControlInvariant {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) : Prop :=
  ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
    (∀ K, M.growthTransport L K = M.growthTransport L' K) ∧
      (M.prepare L).SameGrowthShape (M.prepare L')

/-- The request at which a map is evaluated for a source packet with growth constants `G`: the
side weight raised by the map's side need at the source's growth on the map's preparation.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
def PreparedPacketEvaluationMap.raised {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) (G : PacketRequest m n k b → ℝ)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  R.raiseSideWeight (M.sideNeed R (G (M.prepare R)))

/-- A frame library whose growth constants, of its packets and of the context, read only the
shape of the request. Source: 03-separation.tex:93–103,149–172; 04-calculus.tex:245–313. -/
def FrameLibraryData.GrowthControlInvariant {C : PacketCore Tag F n b} {D : PacketData C}
    {β : Type} {Src : β → SeededFrameAtom C}
    {prepare : PacketRequest m n k b → PacketRequest m n k b}
    {refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R)}
    {ι : Type} {W : ι → FrameAtom C} (L : FrameLibraryData D Src prepare refines W) : Prop :=
  (∀ (i : ι) (R R' : PacketRequest m n k b), R.SameGrowthShape R' →
      L.growthBound i R = L.growthBound i R') ∧
    ∀ R R' : PacketRequest m n k b, R.SameGrowthShape R' →
      L.contextGrowthBound R = L.contextGrowthBound R'

end Hilbert16.Blueprint
