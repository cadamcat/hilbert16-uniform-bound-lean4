import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.MapRoomTransport
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.ConstructedTransportInputs
/-! # The two scalar constructions before selecting the initial retest

The library giving the terminal calls is retained for every substituted
input and derivative word. In the large-clock case the raw fields come
from the actual atomic frame. In the bounded case the normalization is
the selected mapped square sum.
Source: `04-calculus.tex:90–127,245–354,1107–1144`,
`11-counting.tex:838–925`. -/

set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Hilbert16.LocalElimination Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets
open Hilbert16.RawPacketCovers Hilbert16.TerminalAtlas Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.RawPackets.ResidualNormalization Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- Retain the actual large-clock primitive family on the same
packet as the compiled residuals, before normalizing them.
Source: `11-counting.tex:838–879`. -/
def LargeFrame (H : AtomicFrameChart A) (raw : ChartFramedRawData T) : Prop :=
  (∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) ∧
  (∃ (D : TerminalFrameAtomicPacketData A) (X : AtomicFrameContext H)
    (C : FrameAtomicRawCompilation D),
    X.RegisteredForward ∧ AtomicFramePacketConstructionAt H D X ∧ raw.packet = C.toRawData) ∧
  SourcePreparationTransport raw.packet.raw_source ∧ IsFrameLibrarySource raw.packet.raw_source ∧
  FieldTestLaws raw.packet.context ∧ SourcePayloadLaw raw.packet.raw_source

/-- A candidate scalar comes from the actual raw family and must
already have the full complex law. The frame case permits joint
selection of the normalization and its extensions.
Source: `04-calculus.tex:95–109,245–354`, `11-counting.tex:863–895`. -/
def Candidate (H : AtomicFrameChart A) (zero : ∀ q, sequence q ∈ G.zeros)
    (raw : ChartFramedRawData T)
    (N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source) : Prop :=
  RootForwardFreeRoom raw.packet.context.core ∧ ComplexDatumLaw N.normalization.scalar.core ∧
  (LargeFrame H raw ∨
    ∃ bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary,
      let selected := mappedChartFramedCommonSystemWithSquares H bounded zero
      raw = selected.val.1 ∧ HEq N selected.val.2.compilation.normalization)

/-- The selected construction still supplies the original finite
residual formula before any normalization.
Source: `11-counting.tex:838–879`. -/
theorem Candidate.residuals {H : AtomicFrameChart A} {zero : ∀ q, sequence q ∈ G.zeros}
    {raw : ChartFramedRawData T}
    {N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source}
    (c : Candidate H zero raw N) (room : H.roomFree = H.coordinates.freeDomain) :
    Residuals raw.packet := by
  rcases c.2.2 with ⟨_,⟨D,X,C,_,construction,eq⟩,_⟩ | ⟨bounded,eq,_⟩
  · rw [eq]
    exact frame_residuals H D ⟨X,construction⟩ C
  · rw [eq]
    exact mapped_residuals H bounded room

/-- The selected mapped tuple and its own output law give the
bounded candidate on precisely the mapped raw chart.
Source: `11-counting.tex:853–894`. -/
theorem mapped_candidate (H : AtomicFrameChart A)
    (bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (zero : ∀ q, sequence q ∈ G.zeros)
    (room : H.roomFree = H.coordinates.freeDomain)
    (forward : ForwardFreeSet H.signature H.point H.roomFree) :
    ∃ raw : ChartFramedRawData T, ∃ N, Candidate H zero raw N := by
  let selected := mappedChartFramedCommonSystemWithSquares H bounded zero
  let N := selected.val.2.compilation.normalization
  have law : ComplexDatumLaw N.normalization.scalar.core := by
    have eq : N.normalization.scalar.core =
        Hilbert16.PacketCalculus.polyOrdinaryTerminalCore N.recipe.squares.tuple
          (sumSquaresPoly T.equationCount) := selected.property.2
    rw [eq]
    exact selectedSquareOutputLaw H bounded zero room
  have roomLaw {Tag : Type} (K : PacketCore Tag H.signature H.ordinaryCount H.point)
      (eq : K.freeDomain = H.roomFree) : RootForwardFreeRoom K := by
    change ForwardFreeSet H.signature H.point K.freeDomain
    rw [eq]
    exact forward
  exact ⟨selected.val.1,N,mappedChartFramedRaw_forwardFreeRoom H bounded roomLaw,
    law,.inr ⟨bounded,rfl,HEq.rfl⟩⟩

end Hilbert16.TerminalAtlas.RootAdapter
