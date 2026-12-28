import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Reindexing real target sequences

Passing to a subsequence preserves the actual points and lifted representatives.
A request whose smaller ordinary room contains the original smaller room
admits the same sequence.
Source: 03-separation.tex:228–235,1288–1299.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A subsequence remains admissible in a request with a containing ordinary room.
Source: 03-separation.tex:228–235,1288–1299. -/
theorem exists_targets_along {R₁ R₂ : PacketRequest m n k b} (T : PacketTargets C R₁)
    (hroom : R₁.ordinary.smaller ⊆ R₂.ordinary.smaller) (ι : ℕ → ℕ) (hι : StrictMono ι) :
    ∃ T' : PacketTargets C R₂, (∀ q, T'.point q = T.point (ι q)) ∧
      (∀ q, T'.lift q = T.lift (ι q)) := by
  refine ⟨{ firstBand := T.firstBand
            firstBand_zero := T.firstBand_zero
            point := fun q => T.point (ι q)
            point_admissible := fun q => T.point_admissible (ι q)
            lift := fun q => T.lift (ι q)
            lift_real := fun q => T.lift_real (ι q)
            central := fun q => T.central (ι q)
            logarithm := fun q i => T.logarithm (ι q) i
            background := fun q i => T.background (ι q) i
            logarithm_real := fun q i => T.logarithm_real (ι q) i
            background_real := fun q i => T.background_real (ι q) i
            ordinary_range := fun q => hroom (T.ordinary_range (ι q))
            flag := T.flag.reindex ι hι
            flag_saturated := T.flag_saturated.reindex ι hι
            flag_scale := fun q i => T.flag_scale (ι q) i
            flag_background := fun q i => T.flag_background (ι q) i },
    fun q => rfl, fun q => rfl⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
