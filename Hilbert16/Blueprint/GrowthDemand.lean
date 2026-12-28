import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
/-! # Growth demands and shape representatives of requests

Label growth (`PacketLabelGrowth`) reads of the smaller request only its labels, its domain uses and
its derivative words. The growth-demand inclusion is that part of `PacketRequest.Refines`; a growth
constant read at the canonical representative of a request's shape (`PacketRequest.shapeRep`)
depends only on the shape (`PacketRequest.SameGrowthShape`).
Source: 03-separation.tex:93–103,149–172; 04-calculus.tex:245–313,288–304.
-/

noncomputable section

namespace Hilbert16.Blueprint

/-- The demands of `L` that label growth reads lie in those of `R`: labels, domain uses and
derivative words. Source: 03-separation.tex:93–103; 04-calculus.tex:288–304. -/
def PacketRequest.GrowthDemandRefines {m n k : ℕ} {b : Space n}
    (L R : PacketRequest m n k b) : Prop :=
  L.labels ⊆ R.labels ∧
  (∀ u ∈ L.domainUses, u ∈ R.domainUses) ∧
  L.derivatives ⊆ R.derivatives

/-- Refinement gives the growth-demand inclusion. -/
theorem PacketRequest.Refines.growthDemand {m n k : ℕ} {b : Space n}
    {L R : PacketRequest m n k b} (h : L.Refines R) : L.GrowthDemandRefines R :=
  ⟨h.1, h.2.2.2.1, h.2.2.1⟩

/-- The same shape is symmetric. -/
theorem PacketRequest.SameGrowthShape.symm {m n k : ℕ} {b : Space n}
    {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') : L'.SameGrowthShape L :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- The same shape is transitive. -/
theorem PacketRequest.SameGrowthShape.trans {m n k : ℕ} {b : Space n}
    {L L' L'' : PacketRequest m n k b} (h : L.SameGrowthShape L') (h' : L'.SameGrowthShape L'') :
    L.SameGrowthShape L'' :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.1.trans h'.2.2.1, h.2.2.2.trans h'.2.2.2⟩

/-- A request of the same shape has the same growth demands. -/
theorem PacketRequest.GrowthDemandRefines.of_sameShape {m n k : ℕ} {b : Space n}
    {L L' R : PacketRequest m n k b} (h : L'.SameGrowthShape L) (hL : L.GrowthDemandRefines R) :
    L'.GrowthDemandRefines R :=
  ⟨h.1 ▸ hL.1, fun u hu => hL.2.1 u (h.2.1 ▸ hu), h.2.2.2 ▸ hL.2.2⟩

/-- The canonical representative of the shape of a request. -/
def PacketRequest.shapeRep {m n k : ℕ} {b : Space n} (L : PacketRequest m n k b) :
    PacketRequest m n k b :=
  @Classical.epsilon _ ⟨L⟩ (fun L₀ => L₀.SameGrowthShape L)

/-- The representative has the shape of the request. -/
theorem PacketRequest.shapeRep_sameShape {m n k : ℕ} {b : Space n} (L : PacketRequest m n k b) :
    L.shapeRep.SameGrowthShape L :=
  Classical.epsilon_spec (p := fun L₀ => L₀.SameGrowthShape L) ⟨L, rfl, rfl, rfl, rfl⟩

end Hilbert16.Blueprint
