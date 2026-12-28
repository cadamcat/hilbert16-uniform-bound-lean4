import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedWordData
import Hilbert16.Separation.SuccessorFamilies
/-! # Bounded ordinary strips under derivative-word transport -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C₁ C₂ : PacketCore Tag F n b} {D₁ : PacketData C₁} {D₂ : PacketData C₂}
  {R₁ R₂ : PacketRequest m n k b}
  {S₀ : ControlledHistoryFamily D₁ R₁} {S' : ControlledHistoryFamily D₂ R₂}

/-- Following a certified family at an equal or shorter backstep keeps the strip's derivative bound.
Source: `03-separation.tex:91–112,1211–1218`; `04-calculus.tex:46–57`. -/
theorem FamilyFollows.boundedTestStrips (h : FamilyFollows S' S₀) (back : R₂.backstep ≤ R₁.backstep)
    (strip : BoundedTestStrips S₀.family.test) : BoundedTestStrips S'.family.test := by
  obtain ⟨width, M, width_pos, M_nonneg, atStrip⟩ := strip
  refine ⟨width, M, width_pos, M_nonneg, fun q z past thin => ?_⟩
  rw [(h.same q).2.1] at past
  have oldPast : (S₀.family.test q).workingAnchor - R₁.backstep ≤ z.re :=
    (sub_le_sub_left back _).trans past
  rw [h.ordinaryDomain q, (h.same q).2.2.1]
  exact atStrip q z oldPast thin

#print axioms FamilyFollows.boundedTestStrips

end Hilbert16.CleanRoom.JointGrowth
