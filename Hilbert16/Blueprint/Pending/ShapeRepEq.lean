import Hilbert16.Blueprint.GrowthDemand
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # Requests of the same shape have the same representative -/

noncomputable section

namespace Hilbert16.Blueprint

/- Proof sketch. `PacketRequest.shapeRep L` is `@Classical.epsilon _ ⟨L⟩ (fun L₀ => L₀.SameGrowthShape L)`
(GrowthDemand.lean). From `h : L.SameGrowthShape L'` the two predicates are equal:
`funext fun L₀ => propext ⟨fun h₀ => h₀.trans h, fun h₀ => h₀.trans h.symm⟩`
(`SameGrowthShape.trans` / `.symm`, GrowthDemand.lean). Unfold `shapeRep` and rewrite with that
equality; the two `Nonempty` instances are equal by proof irrelevance (`congr 1` or `simp only`).
At most about 10 proof lines. Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
/-- Requests of the same shape have the same shape representative.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
theorem PacketRequest.shapeRep_eq {m n k : ℕ} {b : Space n} {L L' : PacketRequest m n k b}
    (h : L.SameGrowthShape L') : L.shapeRep = L'.shapeRep := by
  -- The two selection predicates agree pointwise: shape equality is transitive and symmetric.
  have hp : (fun L₀ : PacketRequest m n k b => L₀.SameGrowthShape L) =
      (fun L₀ => L₀.SameGrowthShape L') :=
    funext fun L₀ => propext ⟨fun h₀ => h₀.trans h, fun h₀ => h₀.trans h.symm⟩
  unfold PacketRequest.shapeRep
  rw [hp]

end Hilbert16.Blueprint
