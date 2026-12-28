import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- Source: `03-separation.tex:149–172; 04-calculus.tex:64–71`.

Choose constant0 and threshold with empty comparisons; all comparison-expression conditions are vacuous, and the eventual property is True.
Constants: same original family, paths and comparison expressions. -/
theorem eventuallyInThreshold_true {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι) :
    EventuallyInThreshold T (fun _ _ => True) := by
  refine ⟨0, ⟨[]⟩, ?_, ?_⟩
  · simp
  · intro K H hK hRetained
    trivial

end Hilbert16.OneRateLayers
