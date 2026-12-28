import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- A predicate on whole real fields follows equality of the chart indices
and heterogeneous equality of those same fields.

The dependent indices are those of `RealPacketField` in
`Hilbert16.Blueprint.Elimination.PacketCharts`. Eliminate the three count
equalities, then turn the signature and point heterogeneous equalities into
equalities. Eliminate these and the tag equality; rewrite by the whole-field
equality. The remaining goal is the supplied predicate proof. -/
theorem realPacketField_property_of_metadata
    (Property : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n},
      RealPacketField Tag F n b → Prop)
    {Tag₁ Tag₂ : Type} {m₁ n₁ k₁ m₂ n₂ k₂ : ℕ}
    {F₁ : FlagSignature m₁ k₁} {F₂ : FlagSignature m₂ k₂}
    {b₁ : Space n₁} {b₂ : Space n₂}
    {P : RealPacketField Tag₁ F₁ n₁ b₁} {Q : RealPacketField Tag₂ F₂ n₂ b₂}
    (hscale : m₁ = m₂) (hfree : k₁ = k₂) (hordinary : n₁ = n₂)
    (hsignature : HEq F₁ F₂) (hpoint : HEq b₁ b₂) (htag : Tag₁ = Tag₂)
    (hfield : HEq P Q) (hQ : Property Q) : Property P := by
  subst hscale hfree hordinary htag
  have hF : F₁ = F₂ := eq_of_heq hsignature
  have hb : b₁ = b₂ := eq_of_heq hpoint
  subst hF hb
  have hP : P = Q := eq_of_heq hfield
  subst hP
  exact hQ

end Hilbert16.RawPackets
