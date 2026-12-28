import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceLossReindexData
import Hilbert16.Blueprint.Systems
/-! # Numerical source-loss events on selected families -/

namespace Hilbert16.Blueprint

/-- Reindexing retains the same fixed sources before every numerical loss level.
Source: 03-separation.tex:91–112; 04-calculus.tex:407–429.

For each positive epsilon retain the original event's witnesses K₀ and H₀.
The allowed comparison expressions are unchanged by ControlledPacketTests.reindex.
For every later K and H, retain nonnegativity and the original comparison premise,
then apply NumericalSourceLossBounds.reindex with those same K and H.
-/
theorem fixedSourceLossEvent_reindex {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι κ : Type}
    {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
    (U : UniformPacketBounds A E) (D : FixedSourceLossData A E U)
    (hD : FixedSourceLossEvent A E U D) (index : κ → ι) :
    FixedSourceLossEvent (A.reindex index) (fun i => E (index i))
      (U.reindex index) (D.reindex index) := by
  intro epsilon hε
  obtain ⟨K₀, H₀, hallowed, htail⟩ := hD epsilon hε
  refine ⟨K₀, H₀, hallowed, ?_⟩
  intro K H hK hH
  obtain ⟨hKnn, hbounds⟩ := htail K H hK hH
  refine ⟨hKnn, ?_⟩
  intro hcmp
  exact (hbounds hcmp).reindex index

end Hilbert16.Blueprint
