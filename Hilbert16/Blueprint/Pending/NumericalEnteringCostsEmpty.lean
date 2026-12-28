import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
/-! # Numerical entering control for empty source lists -/

noncomputable section

namespace Hilbert16.Blueprint

/-- A source index requires a positive slot in some source decomposition.
`source_count` bounds that slot by `sourceCount`, so count zero is impossible. -/
private theorem false_of_packetSourceIndex_sourceCount_zero
    {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι}
    {Ev : ∀ i, PacketEvaluation core (T.test i)}
    {D : DifferentiatedPacketBounds T Ev} (h : D.sourceCount = 0)
    (s : PacketSourceIndex D.toUniformPacketBounds) : False := by
  have h0 : D.toUniformPacketBounds.sourceCount = 0 := h
  have hc := D.toUniformPacketBounds.source_count s.member s.sign s.band s.atom
    s.requested s.word s.word_requested s.direction
  rw [h0] at hc
  have hi := s.index.isLt
  omega

/- Choose K0 = 0 and the empty threshold for every epsilon. All later K
are nonnegative. For either clause, source_count and h bound the source
decomposition's count by zero, contradicting s.index.isLt. The same
argument proves the original empty-source entering-cost theorem. -/
/-- Empty source lists give one vacuous event for both entering-cost clauses.
Source: 03-separation.tex:149–158,174–204; 04-calculus.tex:407–429. -/
theorem numericalChartFrameEnteringCosts_of_sourceCount_zero {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation core (T.test i)}
    (D : DifferentiatedPacketBounds T Ev) (h : D.sourceCount = 0) :
    NumericalChartFrameEnteringCosts T D := by
  intro _epsilon _hepsilon
  refine ⟨0, { comparisons := [] }, ?_, ?_⟩
  · intro _e he
    cases he
  · intro K _H hK _hH
    refine ⟨hK, ?_⟩
    intro _hbase
    constructor
    · intro s _hnone _z _hz _hready _sign _j _hbelow _hfringe
      exact (false_of_packetSourceIndex_sourceCount_zero h s).elim
    · intro s _j₀ _hsome _z _hz _hready _sign _j _hlt _hbelow _hfringe
      exact (false_of_packetSourceIndex_sourceCount_zero h s).elim

end Hilbert16.Blueprint
