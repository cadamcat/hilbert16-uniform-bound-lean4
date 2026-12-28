import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ComparisonGoodsRooms
/-!
# A cleared collar lies in the earlier fringe

Source: 03-separation.tex:1080–1092.
-/

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies
open Set Hilbert16.Blueprint

/-- Collar clearance places every new collar point in the old fringe and
strictly above the old collar. -/
theorem leaf_collar_placement {sign : Bool} (old new : BandRoom sign) {z : ℂ}
    (hz : z ∈ new.collar) (hstart : old.start < z.re)
    (clear : old.good z.re + old.collarWidth z.re ≤ new.good z.re - new.collarWidth z.re ∧
      new.good z.re + new.collarWidth z.re < old.side z.re) :
    z ∈ old.fringe ∧ old.good z.re + old.collarWidth z.re < signedHeight sign z := by
  have habs : |signedHeight sign z - new.good z.re| < new.collarWidth z.re := hz.2
  rcases abs_lt.mp habs with ⟨hlowv, hupv⟩
  obtain ⟨hloword, _, hupord⟩ := old.ordered z.re hstart
  have hcw := old.collar_positive z.re hstart
  have hsw := old.side_positive z.re hstart
  have habove : old.good z.re + old.collarWidth z.re < signedHeight sign z := by
    linarith [clear.1]
  have hbelow : signedHeight sign z < old.side z.re := by linarith [clear.2]
  refine ⟨?_, habove⟩
  simp only [BandRoom.fringe, BandRoom.domain, Set.mem_ofPred_eq]
  exact ⟨⟨hstart, by linarith, by linarith⟩, by linarith, hbelow.le⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
