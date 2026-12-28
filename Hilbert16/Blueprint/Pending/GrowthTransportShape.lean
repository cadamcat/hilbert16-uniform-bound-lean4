import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # Growth constants read through a shape-invariant transport -/

namespace Hilbert16.Blueprint

/-- A growth constant read through a preparation and a transport,
`L ↦ gt L (g (prep L))`, reads only the shape of `L` when the transport and the preparation read
only shapes and `g` does. Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
theorem PacketRequest.transport_sameShape {m n k : ℕ} {b : Space n}
    {gt : PacketRequest m n k b → ℝ → ℝ} {prep : PacketRequest m n k b → PacketRequest m n k b}
    (hinv : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' →
      (∀ K, gt L K = gt L' K) ∧ (prep L).SameGrowthShape (prep L'))
    {g : PacketRequest m n k b → ℝ}
    (hg : ∀ L L' : PacketRequest m n k b, L.SameGrowthShape L' → g L = g L')
    (L L' : PacketRequest m n k b) (h : L.SameGrowthShape L') :
    gt L (g (prep L)) = gt L' (g (prep L')) := by
  obtain ⟨h1, h2⟩ := hinv L L' h
  rw [h1 (g (prep L)), hg (prep L) (prep L') h2]

end Hilbert16.Blueprint
