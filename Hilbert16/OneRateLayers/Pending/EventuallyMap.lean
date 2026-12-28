import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- Source: `03-separation.tex:149–172; 04-calculus.tex:64–71`.

Keep the same constant/threshold witnesses and comparison-expression proof, and compose the last eventual implication with hPQ.
Constants: same original family, paths and comparison expressions. -/
theorem eventuallyInThreshold_mono {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    {T : ControlledPacketTests F b R ι}
    {P Q : ℝ → RateThreshold m → Prop} (h : EventuallyInThreshold T P)
    (hPQ : ∀ K H, P K H → Q K H) : EventuallyInThreshold T Q := by
  rcases h with ⟨K₀, H₀, hcomparisons, heventually⟩
  refine ⟨K₀, H₀, hcomparisons, ?_⟩
  intro K H hK hH
  exact hPQ K H (heventually K H hK hH)

end Hilbert16.OneRateLayers
