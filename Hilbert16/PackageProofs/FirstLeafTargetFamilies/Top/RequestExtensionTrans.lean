import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TerminalPreparedRoot
/-!
# Composing finite request extensions

The old normalizations stay compatible at every earlier retained join.
Source: 03-separation.tex:91–112,1211–1238.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C}

/-- Two successive extensions preserve every old join and multiplier. -/
theorem leaf_request_extension_trans {R₀ R₁ R₂ : PacketRequest m n k b}
    (first : LaterRequestExtension R₀ R₁) (second : LaterRequestExtension R₁ R₂) :
    LaterRequestExtension R₀ R₂ := by
  rcases first with ⟨r₀₁, e₀₁, p₀₁, s₀₁, w₀₁, n₀₁, t₀₁⟩
  rcases second with ⟨r₁₂, e₁₂, p₁₂, s₁₂, w₁₂, n₁₂, t₁₂⟩
  refine ⟨leaf_request_refines_trans r₀₁ r₁₂,
    fun j hj => (e₀₁ j hj).trans (e₁₂ j (r₀₁.2.1 hj)),
    fun p hp => p₁₂ p (p₀₁ p hp), s₁₂.trans s₀₁, w₀₁.trans w₁₂, ?_,
    fun t ht hj => t₀₁ t (t₁₂ t ht (r₀₁.2.1 hj)) hj⟩
  intro r hr hnot j hj l hl
  by_cases hr₁ : r ∈ R₁.normalizations
  · exact n₀₁ r hr₁ hnot j hj l hl
  · exact n₁₂ r hr hr₁ j (r₀₁.2.1 hj) l hl

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
