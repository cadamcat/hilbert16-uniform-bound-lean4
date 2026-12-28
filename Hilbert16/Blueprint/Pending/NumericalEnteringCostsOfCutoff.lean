import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.NumericalChartFrameControl
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.Pending.CutoffEnteringEvent
/-! # Numerical entering control for cutoff sources -/

noncomputable section

namespace Hilbert16.Blueprint

/- Apply cutoff_enteringExceptional_eventually to the same D's uniform
bounds, fixed data and source event. Keep its K0,H0 and every later K,H,
including both readiness premises. Its cutoff clause is the required first
conjunct. For a join source, hcut contradicts joinIndex = some j0. -/
/-- An all-cutoff source witness retains its guarded numerical entering event.
Source: 03-separation.tex:149–158,174–204; 04-calculus.tex:407–429. -/
theorem numericalChartFrameEnteringCosts_of_cutoff {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {core : PacketCore Tag F n b}
    {R : PacketRequest m n k b} {ι : Type} (T : ControlledPacketTests F b R ι)
    {Ev : ∀ i, PacketEvaluation core (T.test i)}
    (D : DifferentiatedPacketBounds T Ev)
    (hcut : ∀ s : PacketSourceIndex D.toUniformPacketBounds,
      s.term.mechanism.joinIndex = none) :
    NumericalChartFrameEnteringCosts T D := by
  unfold NumericalChartFrameEnteringCosts
  intro epsilon hepsilon
  obtain ⟨K₀, H₀, hallowed, hlater⟩ :=
    Hilbert16.OneRateLayers.cutoff_enteringExceptional_eventually T
      D.toUniformPacketBounds D.fixedSourceLossData D.sourceLossEvent epsilon hepsilon
  refine ⟨K₀, H₀, hallowed, ?_⟩
  intro K H hK hH
  obtain ⟨hK0, hcutoff⟩ := hlater K H hK hH
  refine ⟨hK0, ?_⟩
  intro hbase
  refine ⟨hcutoff hbase, ?_⟩
  intro s j₀ hj
  exact absurd ((hcut s).symm.trans hj) (by simp)

end Hilbert16.Blueprint
