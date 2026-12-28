import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.OneRateLayers.PathSupply

open Set Filter Hilbert16.Blueprint

/-- Common angular controls depend on an anchor family only through its tests. -/
theorem UniformAnchorGeometry.ofFamilyEq {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {R : PacketRequest m n k b}
    {T : PacketTargets C R} {expressions : List (RateExpression m)}
    {I I₀ : IndependentAnchorTests T expressions} (h : I.family = I₀.family)
    (G : UniformAnchorGeometry I₀) : Nonempty (UniformAnchorGeometry I) := by
  refine ⟨{
    start := G.start
    path_bound := ?_
    polylogPower := G.polylogPower
    polylog_bound := ?_
    bufferPower := G.bufferPower
    buffer_bound := ?_
    sideWeight := G.sideWeight
    side_weight_bound := ?_
    epsilon := G.epsilon
    epsilon_positive := G.epsilon_positive
    epsilon_fixed := ?_
  }⟩
  · intro q
    rw [h]
    exact G.path_bound q
  · intro q
    rw [h]
    exact G.polylog_bound q
  · intro q
    rw [h]
    exact G.buffer_bound q
  · intro q
    rw [h]
    exact G.side_weight_bound q
  · intro q j
    rw [h]
    exact G.epsilon_fixed q j

end Hilbert16.OneRateLayers.PathSupply
