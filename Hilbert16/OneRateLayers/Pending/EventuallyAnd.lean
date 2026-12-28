import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.ChartResponse
noncomputable section

namespace Hilbert16.OneRateLayers

open Set Filter Hilbert16.Blueprint

/-- Source: `03-separation.tex:149–172; 04-calculus.tex:64–71`.

Take max of the two starting constants and concatenate the two threshold comparison lists. Each expression still belongs to the family, and readiness/retention for the combined threshold implies the two old conditions.
Constants: same original family, paths and comparison expressions. -/
theorem eventuallyInThreshold_and {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {R : PacketRequest m n k b} {ι : Type}
    (T : ControlledPacketTests F b R ι)
    {P Q : ℝ → RateThreshold m → Prop} (hP : EventuallyInThreshold T P)
    (hQ : EventuallyInThreshold T Q) : EventuallyInThreshold T (fun K H => P K H ∧ Q K H) := by
  rcases hP with ⟨KP, HP, hPexpressions, hP⟩
  rcases hQ with ⟨KQ, HQ, hQexpressions, hQ⟩
  refine ⟨max KP KQ, ⟨HP.comparisons ++ HQ.comparisons⟩, ?_, ?_⟩
  · intro e he
    rcases List.mem_append.mp he with heP | heQ
    · exact hPexpressions e heP
    · exact hQexpressions e heQ
  · intro K H hK hretained
    constructor
    · apply hP K H
      · exact le_trans (le_max_left KP KQ) hK
      · intro e he
        exact hretained e (List.mem_append.mpr (Or.inl he))
    · apply hQ K H
      · exact le_trans (le_max_right KP KQ) hK
      · intro e he
        exact hretained e (List.mem_append.mpr (Or.inr he))

end Hilbert16.OneRateLayers
